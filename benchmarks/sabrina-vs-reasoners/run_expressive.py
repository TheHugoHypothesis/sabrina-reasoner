#!/usr/bin/env python3
"""Compare two SABRINA builds on a fixed Linux classification workload."""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
from statistics import median
import subprocess
import time


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def classification_hash(result):
    hierarchy = result["classification"]
    canonical = {
        **hierarchy,
        **{key: sorted(hierarchy[key]) for key in ("classes", "unsatisfiable", "subsumptions")},
        "equivalences": sorted(map(sorted, hierarchy["equivalences"])),
        "direct_parents": {key: sorted(value) for key, value in hierarchy["direct_parents"].items()},
    }
    return hashlib.sha256(json.dumps(canonical, sort_keys=True).encode()).hexdigest()


def pair_counts(path):
    events = Counter()
    decoder = json.JSONDecoder()
    started, settled, outcomes = set(), set(), {}
    for line in path.read_text(errors="replace").splitlines():
        if line.startswith("sabrina-pair "):
            payload = line.removeprefix("sabrina-pair ")
            try:
                pair, end = decoder.raw_decode(payload)
                event = json.loads(payload[end:])
            except json.JSONDecodeError:
                events["incomplete_lines"] += 1
                continue
            pair = json.dumps(pair)
            events[event["event"]] += 1
            if event["event"] == "start":
                started.add(pair)
            elif event["event"] == "bounded_result":
                events["bounded_visits"] += event["visits"]
            elif event["event"] == "settled":
                events[f"settled_{event['path']}_{event['outcome']}"] += 1
                if event.get("model"):
                    events[f"settled_{event['path']}_with_model"] += 1
            elif event["event"] == "verdict":
                settled.add(pair)
        elif line.startswith("sabrina-pair-outcome "):
            try:
                row = json.loads(line.removeprefix("sabrina-pair-outcome "))
            except json.JSONDecodeError:
                events["incomplete_lines"] += 1
                continue
            outcomes[json.dumps(row["pair"])] = row["status"]
        elif line.startswith("sabrina-pair-locality-summary ") and len(line.split()) == 4:
            _, candidates, left_modules, eligible = line.split()
            events.update(candidates=int(candidates), left_modules=int(left_modules), locality_eligible=int(eligible))
    # Candidates never queried were settled by facts recorded for other pairs.
    for pair, status in outcomes.items():
        if pair not in started:
            events[f"pruned_{status}"] += 1
    events["queried_pairs"] = len(started)
    events["unfinished_pairs"] = len(started - settled)
    events["outcomes_reported"] = len(outcomes)
    return dict(events)


def run(command, prefix, timeout_s, trace):
    stdout_path = prefix.with_suffix(".json")
    stderr_path = prefix.with_suffix(".stderr")
    start = time.monotonic()
    timed_out = False
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        process = subprocess.Popen(command, stdout=stdout, stderr=stderr, start_new_session=True)
        try:
            while True:
                pid, status, usage = os.wait4(process.pid, os.WNOHANG)
                if pid:
                    break
                remaining = timeout_s - (time.monotonic() - start)
                if remaining <= 0:
                    timed_out = True
                    os.killpg(process.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(process.pid, 0)
                    break
                time.sleep(min(remaining, 0.02))
        except BaseException:
            os.killpg(process.pid, signal.SIGKILL)
            _, status, _ = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
            raise
    process.returncode = os.waitstatus_to_exitcode(status)
    row = {
        "wall_s": round(time.monotonic() - start, 4),
        "cpu_s": round(usage.ru_utime + usage.ru_stime, 4),
        "peak_rss_mib": round(usage.ru_maxrss / 1024, 2),
        "timeout": timed_out,
        "exit_code": process.returncode,
    }
    if trace:
        row["pair_counts"] = pair_counts(stderr_path)
    if not timed_out and process.returncode == 0:
        try:
            payload = json.loads(stdout_path.read_bytes())
            row.update(verdict=payload.get("verdict"), lean_verified=payload.get("lean_verified", False))
            if row["verdict"] == "CLASSIFIED" and row["lean_verified"]:
                row["classification_sha256"] = classification_hash(payload)
        except (ValueError, KeyError, TypeError) as error:
            row["output_error"] = str(error)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("manifest", "baseline", "candidate", "out-dir"):
        parser.add_argument(f"--{key}", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--profile-pairs", action="store_true")
    args = parser.parse_args()
    if args.workers < 1 or args.repeat < 1:
        parser.error("worker and repetition counts must be positive")
    base_dir = args.manifest.resolve().parent
    cases = json.loads(args.manifest.read_text())
    ids = set()
    for case in cases:
        case_id = case["id"]
        if not re.fullmatch(r"[A-Za-z0-9_-]+", case_id) or case_id in ids:
            parser.error(f"unsafe or duplicate case id: {case_id!r}")
        ids.add(case_id)
        case.setdefault("timeout_s", 90)
        if case["timeout_s"] <= 0:
            parser.error(f"timeout must be positive for {case_id}")
        for key in ("input", "catalog"):
            if key in case:
                path = (base_dir / case[key]).resolve()
                case[key] = str(path)
                digest = sha256(path)
                expected = case.get(f"{key}_sha256")
                if expected is not None and expected != digest:
                    parser.error(f"{key} hash differs for {case_id}")
                case[f"{key}_sha256"] = digest
    builds = {"baseline": args.baseline.resolve(), "candidate": args.candidate.resolve()}
    args.out_dir.mkdir(parents=True, exist_ok=False)
    metadata = {
        "platform": platform.platform(),
        "workers": args.workers,
        "repetitions": args.repeat,
        "profile_pairs": args.profile_pairs,
        "cases": cases,
        "builds": {name: {"path": str(path), "sha256": sha256(path)} for name, path in builds.items()},
    }
    (args.out_dir / "manifest.json").write_text(json.dumps(metadata, indent=2) + "\n")
    hashes = {case_id: set() for case_id in ids}
    runs = {(case_id, name): [] for case_id in ids for name in builds}
    failures = False
    with (args.out_dir / "results.jsonl").open("w") as results:
        for repetition in range(1, args.repeat + 1):
            order = list(builds) if repetition % 2 else list(reversed(builds))
            for case in cases:
                for name in order:
                    case_id = case["id"]
                    command = [str(builds[name]), "--workers", str(args.workers)]
                    if args.profile_pairs:
                        command.append("--profile-pairs")
                    if "catalog" in case:
                        command.extend(["--catalog", case["catalog"]])
                    command.extend(["--classify", case["input"]])
                    row = run(command, args.out_dir / f"{case_id}-{name}-{repetition}",
                              case["timeout_s"], args.profile_pairs)
                    row.update(case=case_id, build=name, repetition=repetition, timeout_s=case["timeout_s"])
                    runs[case_id, name].append(row)
                    digest = row.get("classification_sha256")
                    if digest:
                        hashes[case_id].add(digest)
                    elif not row["timeout"]:
                        failures = True
                    print(json.dumps(row), file=results, flush=True)
                    outcome = "timeout" if row["timeout"] else row.get("verdict") or "failed"
                    print(f"{case_id} {name} #{repetition}: {outcome} in {row['wall_s']:.3f} s", flush=True)
    mismatches = sorted(case_id for case_id, digests in hashes.items() if len(digests) > 1)
    summary = []
    for (case_id, name), rows in sorted(runs.items()):
        complete = [row for row in rows if "classification_sha256" in row]
        metrics = {}
        for key in ("wall_s", "cpu_s", "peak_rss_mib"):
            values = [row[key] for row in complete]
            if values:
                metrics[key] = {"median": median(values), "min": min(values), "max": max(values)}
        entry = {"case": case_id, "build": name, "completed": len(complete),
                 "timeouts": sum(row["timeout"] for row in rows), "metrics": metrics}
        if args.profile_pairs:
            # Keep each run's counters, timed-out runs included, so early stops stay visible.
            entry["pair_counts"] = [dict(row.get("pair_counts", {}), timeout=row["timeout"])
                                    for row in rows]
        summary.append(entry)
    (args.out_dir / "summary.json").write_text(json.dumps(
        {"comparisons": summary, "classification_mismatches": mismatches}, indent=2) + "\n")
    if mismatches:
        print("Classification hash mismatch: " + ", ".join(mismatches))
    return int(failures or bool(mismatches))


if __name__ == "__main__":
    raise SystemExit(main())
