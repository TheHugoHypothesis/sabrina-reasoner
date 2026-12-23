import Sabrina.Calculi.Saturation.ParallelEL
import Proofs.Calculi.Saturation.EL
import Proofs.Calculi.Saturation.CompactTaxonomy
import Proofs.Semantics.OWL2.ClassHierarchy
import Proofs.Calculi.Tableau.SROIQD.CoreCompleteness

/-! Proofs about `Sabrina.Calculi.Saturation.ParallelEL`. -/

namespace Sabrina.OWL2.ParallelEL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification

private theorem checkInternTable_valid {t : InternTable} {origAxs : Array ELAxiom}
    {intAxs : Array IntELAxiom} {nw : Nat}
    (h : checkInternTable t origAxs intAxs nw = true) :
    InternValid t origAxs intAxs := by
  unfold checkInternTable at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnc, hc0⟩, hc1⟩, hnr⟩, hr0⟩, hr1⟩, hci⟩, hri⟩, hsz⟩, hax⟩ := h
  simp only [allRangePar_iff] at hci hri hax
  refine ⟨hnc, hc0, hc1, hnr, hr0, hr1, ?_, ?_, hsz, ?_⟩
  · intro i hi
    have hci' := hci i hi
    have hget : t.classes[i]? = some t.classes[i] := Array.getElem?_eq_getElem hi
    rw [hget] at hci'
    simp only [InternTable.clsName, hget, Option.getD_some]
    exact beq_iff_eq.mp hci'
  · intro r hr
    have hri' := hri r hr
    have hget : t.roles[r]? = some t.roles[r] := Array.getElem?_eq_getElem hr
    rw [hget] at hri'
    simp only [InternTable.roleName, hget, Option.getD_some]
    exact beq_iff_eq.mp hri'
  · intro i hi
    have hax' := hax i hi
    have hi2 : i < origAxs.size := hsz ▸ hi
    have hg1 : intAxs[i]? = some intAxs[i] := Array.getElem?_eq_getElem hi
    have hg2 : origAxs[i]? = some origAxs[i] := Array.getElem?_eq_getElem hi2
    rw [hg1, hg2] at hax'
    simp only [Bool.and_eq_true, beq_iff_eq] at hax'
    exact ⟨intAxs[i], origAxs[i], hg1, hg2, hax'.1, hax'.2⟩

private theorem InternValid.clsName_zero {t orig intA} (hv : InternValid t orig intA) :
    t.clsName 0 = thing := by simp [InternTable.clsName, hv.cls0]

private theorem InternValid.clsName_one {t orig intA} (hv : InternValid t orig intA) :
    t.clsName 1 = nothing := by simp [InternTable.clsName, hv.cls1]

private theorem InternValid.clsName_inj {t orig intA} (hv : InternValid t orig intA)
    {i j : Nat} (hi : i < t.classes.size) (hj : j < t.classes.size)
    (heq : t.clsName i = t.clsName j) : i = j := by
  have h1 := hv.clsInv i hi
  have h2 := hv.clsInv j hj
  rw [heq] at h1; rw [h1] at h2
  exact Option.some.inj h2

private theorem InternValid.roleName_inj {t orig intA} (hv : InternValid t orig intA)
    {r s : Nat} (hr : r < t.roles.size) (hs : s < t.roles.size)
    (heq : t.roleName r = t.roleName s) : r = s := by
  have h1 := hv.roleInv r hr
  have h2 := hv.roleInv s hs
  rw [heq] at h1; rw [h1] at h2
  exact Option.some.inj h2

private theorem InternValid.ax_mem_orig {t orig intA} (hv : InternValid t orig intA)
    {axIdx : Nat} {ia : IntELAxiom} (hget : intA[axIdx]? = some ia) :
    ia.toELAxiom t ∈ orig.toList := by
  have hi : axIdx < intA.size := Classical.byContradiction fun hge => by
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  obtain ⟨ia', oa, h1, h2, hmatch, _⟩ := hv.axMatch axIdx hi
  rw [hget] at h1; cases h1
  rw [hmatch]
  have hi2 : axIdx < orig.size := hv.sizeEq ▸ hi
  rw [Array.getElem?_eq_getElem hi2] at h2; cases h2
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hi2)

private theorem arrBinSearchNatGo_sound (arr : Array Nat) (k : Nat) (lo hi : USize)
    (hhi : hi.toNat ≤ arr.size) {pos : Nat}
    (h : arrBinSearchNatGo arr k lo hi hhi = some pos) : arr[pos]? = some k := by
  unfold arrBinSearchNatGo at h
  split at h
  · rename_i hlt
    have hp := usize_mid_props (USize.lt_iff_toNat_lt.mp hlt)
    dsimp only at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      have hpos : (lo + (hi - lo) >>> 1).toNat < arr.size := Nat.lt_of_lt_of_le hp.2.1 hhi
      rw [Array.getElem?_eq_getElem hpos]
      simp only [Option.some.injEq]
      simpa [Array.uget] using beq_iff_eq.mp heq
    · split at h
      · exact arrBinSearchNatGo_sound arr k _ hi hhi h
      · exact arrBinSearchNatGo_sound arr k lo _ _ h
  · cases h
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := hp.2.2; have := hp.1; have := hp.2.1; omega
  · have := hp.2.1; omega

private theorem arrBinSearchNat_sound {arr : Array Nat} {k pos : Nat}
    (h : arrBinSearchNat arr k = some pos) : arr[pos]? = some k :=
  arrBinSearchNatGo_sound arr k 0 arr.usize (by simpa [Array.usize] using Nat.mod_le arr.size _) h

private theorem arrBinSearchPairGo_sound (arr : Array (Nat × Nat)) (k : Nat × Nat) (lo hi : USize)
    (hhi : hi.toNat ≤ arr.size) {pos : Nat}
    (h : arrBinSearchPairGo arr k lo hi hhi = some pos) : arr[pos]? = some k := by
  unfold arrBinSearchPairGo at h
  split at h
  · rename_i hlt
    have hp := usize_mid_props (USize.lt_iff_toNat_lt.mp hlt)
    dsimp only at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      have hpos : (lo + (hi - lo) >>> 1).toNat < arr.size := Nat.lt_of_lt_of_le hp.2.1 hhi
      rw [Array.getElem?_eq_getElem hpos]
      simp only [Option.some.injEq]
      simpa [Array.uget] using beq_iff_eq.mp heq
    · split at h
      · exact arrBinSearchPairGo_sound arr k _ hi hhi h
      · exact arrBinSearchPairGo_sound arr k lo _ _ h
  · cases h
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := hp.2.2; have := hp.1; have := hp.2.1; omega
  · have := hp.2.1; omega

private theorem arrBinSearchPair_sound {arr : Array (Nat × Nat)} {k : Nat × Nat} {pos : Nat}
    (h : arrBinSearchPair arr k = some pos) : arr[pos]? = some k :=
  arrBinSearchPairGo_sound arr k 0 arr.usize (by simpa [Array.usize] using Nat.mod_le arr.size _) h

private theorem checkCertSound_holds {dm : DatatypeMap}
    {t : InternTable} {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom}
    {cert : ELCertState} {nw : Nat}
    (hv : InternValid t origAxs intAxs)
    (hchk : checkCertSound intAxs cert nw = true)
    {i : Interpretation dm} (hsat : satisfies i (elOntology origAxs.toList)) :
    (∀ rk,
      (∀ x b rsn, cert.getSub? x b = some (rk, rsn) →
        elGoalHolds i (.sub (t.clsName x) (t.clsName b))) ∧
      (∀ r x y rsn, cert.getRel? r x y = some (rk, rsn) →
        elGoalHolds i (.rel (t.roleName r) (t.clsName x) (t.clsName y)))) := by
  unfold checkCertSound at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hskSz, hswSz⟩, hrkSz⟩, hrwSz⟩, hall⟩ := hchk
  simp only [allRangePar_iff] at hall
  have hsubOk : ∀ x b rk rsn, cert.getSub? x b = some (rk, rsn) →
      checkSubReason intAxs cert x b rk rsn = true := by
    intro x b rk rsn hget
    unfold ELCertState.getSub? at hget
    cases hskx : cert.subKeys[x]? with
    | none => rw [hskx] at hget; cases hget
    | some sks =>
      cases hswx : cert.subWits[x]? with
      | none => rw [hskx, hswx] at hget; cases hget
      | some sws =>
        rw [hskx, hswx] at hget
        dsimp only at hget
        cases hbin : arrBinSearchNat sks b with
        | none => rw [hbin] at hget; cases hget
        | some pos =>
          rw [hbin, Option.bind_some] at hget
          have hxlt : x < cert.numClasses := by
            rw [← hskSz]
            exact Classical.byContradiction fun hge => by
              rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hskx; cases hskx
          have hx := hall x hxlt
          have hrklt : x < cert.relKeys.size := hrkSz ▸ hxlt
          have hrwlt : x < cert.relWits.size := hrwSz ▸ hxlt
          rw [hskx, hswx, Array.getElem?_eq_getElem hrklt, Array.getElem?_eq_getElem hrwlt] at hx
          simp only [Bool.and_eq_true, beq_iff_eq, allRangeSeq_iff] at hx
          have hposKey := arrBinSearchNat_sound hbin
          have hposLt : pos < sks.size := Classical.byContradiction fun hge => by
            rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hposKey; cases hposKey
          have hstep := hx.1.2 pos (Nat.zero_le _) hposLt
          rw [hposKey, hget] at hstep
          exact hstep
  have hrelOk : ∀ r x y rk rsn, cert.getRel? r x y = some (rk, rsn) →
      checkRelReason intAxs cert r x y rk rsn = true := by
    intro r x y rk rsn hget
    unfold ELCertState.getRel? at hget
    cases hrkx : cert.relKeys[x]? with
    | none => rw [hrkx] at hget; cases hget
    | some rks =>
      cases hrwx : cert.relWits[x]? with
      | none => rw [hrkx, hrwx] at hget; cases hget
      | some rws =>
        rw [hrkx, hrwx] at hget
        dsimp only at hget
        cases hbin : arrBinSearchPair rks (r, y) with
        | none => rw [hbin] at hget; cases hget
        | some pos =>
          rw [hbin, Option.bind_some] at hget
          have hxlt : x < cert.numClasses := by
            rw [← hrkSz]
            exact Classical.byContradiction fun hge => by
              rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrkx; cases hrkx
          have hx := hall x hxlt
          have hsklt : x < cert.subKeys.size := hskSz ▸ hxlt
          have hswlt : x < cert.subWits.size := hswSz ▸ hxlt
          rw [Array.getElem?_eq_getElem hsklt, Array.getElem?_eq_getElem hswlt, hrkx, hrwx] at hx
          simp only [Bool.and_eq_true, beq_iff_eq, allRangeSeq_iff] at hx
          have hposKey := arrBinSearchPair_sound hbin
          have hposLt : pos < rks.size := Classical.byContradiction fun hge => by
            rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hposKey; cases hposKey
          have hstep := hx.2 pos (Nat.zero_le _) hposLt
          rw [hposKey, hget] at hstep
          exact hstep
  intro rk
  induction rk using Nat.strongRecOn with
  | ind rk ih =>
    constructor
    · intro x b rsn hget
      have hr := hsubOk x b rk rsn hget
      cases rsn with
      | refl =>
        simp only [checkSubReason, beq_iff_eq] at hr; subst hr
        exact fun _ hu => hu
      | top =>
        simp only [checkSubReason, beq_iff_eq] at hr; subst hr
        rw [hv.clsName_zero]
        exact fun u _ => i.thingExt u
      | cr1 a axIdx =>
        simp only [checkSubReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨hax, hp⟩ := hr
        cases hpa : cert.getSub? x a with
        | none => rw [hpa] at hp; cases hp
        | some p =>
          rw [hpa] at hp
          have hlt : p.1 < rk := decide_eq_true_eq.mp hp
          have hA := (ih p.1 hlt).1 x a p.2 hpa
          have hmem := hv.ax_mem_orig hax
          have hsatAx := hsat _ (List.mem_map_of_mem hmem)
          exact fun u hu => hsatAx u (hA u hu)
      | cr2 a1 a2 axIdx =>
        simp only [checkSubReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨hax, hp⟩ := hr
        cases hp1 : cert.getSub? x a1 with
        | none => rw [hp1] at hp; cases hp
        | some p1 =>
          cases hp2 : cert.getSub? x a2 with
          | none => rw [hp1, hp2] at hp; cases hp
          | some p2 =>
            rw [hp1, hp2] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            have hA1 := (ih p1.1 hp.1).1 x a1 p1.2 hp1
            have hA2 := (ih p2.1 hp.2).1 x a2 p2.2 hp2
            have hmem := hv.ax_mem_orig hax
            have hsatAx := hsat _ (List.mem_map_of_mem hmem)
            exact fun u hu => hsatAx u ⟨hA1 u hu, hA2 u hu⟩
      | cr4 r y a axIdx =>
        simp only [checkSubReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨hax, hp⟩ := hr
        cases hpr : cert.getRel? r x y with
        | none => rw [hpr] at hp; cases hp
        | some pr =>
          cases hpa : cert.getSub? y a with
          | none => rw [hpr, hpa] at hp; cases hp
          | some pa =>
            rw [hpr, hpa] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            have hRel := (ih pr.1 hp.1).2 r x y pr.2 hpr
            have hA := (ih pa.1 hp.2).1 y a pa.2 hpa
            have hmem := hv.ax_mem_orig hax
            have hsatAx := hsat _ (List.mem_map_of_mem hmem)
            intro u hu
            obtain ⟨v, hruv, hyv⟩ := hRel u hu
            exact hsatAx u ⟨v, hruv, hA v hyv⟩
      | cr5 r y =>
        simp only [checkSubReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨rfl, hp⟩ := hr
        cases hpr : cert.getRel? r x y with
        | none => rw [hpr] at hp; cases hp
        | some pr =>
          cases hpb : cert.getSub? y 1 with
          | none => rw [hpr, hpb] at hp; cases hp
          | some pb =>
            rw [hpr, hpb] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            have hRel := (ih pr.1 hp.1).2 r x y pr.2 hpr
            have hBot := (ih pb.1 hp.2).1 y 1 pb.2 hpb
            rw [hv.clsName_one] at hBot ⊢
            intro u hu
            obtain ⟨v, _, hyv⟩ := hRel u hu
            exact absurd (hBot v hyv) (i.nothingExt v)
      | cr3 _ _ | cr10 _ _ | cr11 _ _ _ _ | crRefl _ => simp [checkSubReason] at hr
    · intro r x y rsn hget
      have hr := hrelOk r x y rk rsn hget
      cases rsn with
      | crRefl axIdx =>
        simp only [checkRelReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨rfl, hax⟩ := hr
        have hmem := hv.ax_mem_orig hax
        have hsatAx := hsat _ (List.mem_map_of_mem hmem)
        exact fun u hu => ⟨u, hsatAx u, hu⟩
      | cr3 a axIdx =>
        simp only [checkRelReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨hax, hp⟩ := hr
        cases hpa : cert.getSub? x a with
        | none => rw [hpa] at hp; cases hp
        | some pa =>
          rw [hpa] at hp
          have hlt : pa.1 < rk := decide_eq_true_eq.mp hp
          have hA := (ih pa.1 hlt).1 x a pa.2 hpa
          have hmem := hv.ax_mem_orig hax
          have hsatAx := hsat _ (List.mem_map_of_mem hmem)
          exact fun u hu => hsatAx u (hA u hu)
      | cr10 r0 axIdx =>
        simp only [checkRelReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨hax, hp⟩ := hr
        cases hpr : cert.getRel? r0 x y with
        | none => rw [hpr] at hp; cases hp
        | some pr =>
          rw [hpr] at hp
          have hlt : pr.1 < rk := decide_eq_true_eq.mp hp
          have hRel := (ih pr.1 hlt).2 r0 x y pr.2 hpr
          have hmem := hv.ax_mem_orig hax
          have hsatAx := hsat _ (List.mem_map_of_mem hmem)
          intro u hu
          obtain ⟨v, hruv, hyv⟩ := hRel u hu
          exact ⟨v, hsatAx u v hruv, hyv⟩
      | cr11 r1 r2 mid axIdx =>
        simp only [checkRelReason, Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨hax, hp⟩ := hr
        cases hp1 : cert.getRel? r1 x mid with
        | none => rw [hp1] at hp; cases hp
        | some p1 =>
          cases hp2 : cert.getRel? r2 mid y with
          | none => rw [hp1, hp2] at hp; cases hp
          | some p2 =>
            rw [hp1, hp2] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            have hR1 := (ih p1.1 hp.1).2 r1 x mid p1.2 hp1
            have hR2 := (ih p2.1 hp.2).2 r2 mid y p2.2 hp2
            have hmem := hv.ax_mem_orig hax
            have hsatAx := hsat _ (List.mem_map_of_mem hmem)
            intro u hu
            obtain ⟨v, hr1, hmv⟩ := hR1 u hu
            obtain ⟨w, hr2, hyw⟩ := hR2 v hmv
            exact ⟨w, hsatAx u w ⟨v, hr1, w, hr2, rfl⟩, hyw⟩
      | refl | top | cr1 _ _ | cr2 _ _ _ | cr4 _ _ _ _ | cr5 _ _ => simp [checkRelReason] at hr

private theorem hasSub_iff_exists_getSub_of_sizes {cert : ELCertState} {x b : Nat}
    (hsz : cert.subWits.size = cert.subKeys.size)
    (helem : ∀ (i : Nat) (hi : i < cert.subKeys.size),
      (cert.subWits[i]'(hsz ▸ hi)).size = cert.subKeys[i].size) :
    cert.hasSub x b = true ↔ ∃ p, cert.getSub? x b = some p := by
  unfold ELCertState.hasSub ELCertState.getSub?
  cases hsk : cert.subKeys[x]? with
  | none => simp
  | some ks =>
    have hxLt : x < cert.subKeys.size := Classical.byContradiction fun hge => by
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsk; cases hsk
    have hsw : cert.subWits[x]? = some (cert.subWits[x]'(hsz ▸ hxLt)) :=
      Array.getElem?_eq_getElem (hsz ▸ hxLt)
    rw [hsw]
    dsimp only
    cases hbin : arrBinSearchNat ks b with
    | none => simp
    | some pos =>
      simp only [Option.isSome_some, Option.bind_some, true_iff]
      have hposKey := arrBinSearchNat_sound hbin
      have hposLt : pos < ks.size := Classical.byContradiction fun hge => by
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hposKey; cases hposKey
      have hksEq : ks = cert.subKeys[x] := by
        rw [Array.getElem?_eq_getElem hxLt] at hsk; exact Option.some.inj hsk.symm
      have hposW : pos < (cert.subWits[x]'(hsz ▸ hxLt)).size := (helem x hxLt).symm ▸ hksEq ▸ hposLt
      exact ⟨(cert.subWits[x]'(hsz ▸ hxLt))[pos], Array.getElem?_eq_getElem hposW⟩

private theorem checkCertSound_subSizes {intAxs : Array IntELAxiom} {cert : ELCertState} {nw : Nat}
    (hchk : checkCertSound intAxs cert nw = true) :
    ∃ hsz : cert.subWits.size = cert.subKeys.size,
    ∀ (i : Nat) (hi : i < cert.subKeys.size),
      (cert.subWits[i]'(hsz ▸ hi)).size = cert.subKeys[i].size := by
  unfold checkCertSound at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hskSz, hswSz⟩, hrkSz⟩, hrwSz⟩, hall⟩ := hchk
  simp only [allRangePar_iff] at hall
  refine ⟨hswSz.trans hskSz.symm, fun i hi => ?_⟩
  have hxi := hall i (hskSz ▸ hi)
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (hswSz ▸ hskSz ▸ hi),
      Array.getElem?_eq_getElem (hrkSz ▸ hskSz ▸ hi), Array.getElem?_eq_getElem (hrwSz ▸ hskSz ▸ hi)] at hxi
  simp only [Bool.and_eq_true, beq_iff_eq] at hxi
  exact hxi.1.1.1.symm

theorem checkCertSound_entails_sub {dm : DatatypeMap}
    {t : InternTable} {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom}
    {cert : ELCertState} {nw x b : Nat}
    (hv : InternValid t origAxs intAxs)
    (hchk : checkCertSound intAxs cert nw = true)
    (hsub : cert.hasSub x b = true) :
    Entails dm (elOntology origAxs.toList) [.subClassOf (.named (t.clsName x)) (.named (t.clsName b))] := by
  have hszs := checkCertSound_subSizes hchk
  obtain ⟨⟨rk, rsn⟩, hget⟩ := (hasSub_iff_exists_getSub_of_sizes hszs.1 hszs.2).mp hsub
  intro i ⟨assign, hsat⟩
  refine ⟨assign, fun q hq => ?_⟩
  rcases List.mem_singleton.mp hq with rfl
  exact (checkCertSound_holds hv hchk hsat rk).1 x b rsn hget

theorem checkCertSound_inconsistent {dm : DatatypeMap}
    {t : InternTable} {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom}
    {cert : ELCertState} {nw : Nat}
    (hv : InternValid t origAxs intAxs)
    (hchk : checkCertSound intAxs cert nw = true)
    (hbot : cert.hasSub 0 1 = true) :
    ¬ Satisfiable dm (elOntology origAxs.toList) := by
  rintro ⟨i, assign, hsat⟩
  have hszs := checkCertSound_subSizes hchk
  obtain ⟨⟨rk, rsn⟩, hget⟩ := (hasSub_iff_exists_getSub_of_sizes hszs.1 hszs.2).mp hbot
  have h := (checkCertSound_holds hv hchk hsat rk).1 0 1 rsn hget
  rw [hv.clsName_zero, hv.clsName_one] at h
  obtain ⟨u⟩ := (i.withAnonymous assign).objectNonempty
  exact (i.withAnonymous assign).nothingExt u (h u ((i.withAnonymous assign).thingExt u))

private theorem array_all_mem_of_getElem?_eq_some {α : Type} {arr : Array α} {p : α → Bool}
    {pos : Nat} {x : α} (hall : arr.all p = true) (hget : arr[pos]? = some x) :
    p x = true := by
  have hlt : pos < arr.size := Classical.byContradiction fun hge => by
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  rw [Array.getElem?_eq_getElem hlt] at hget
  cases hget
  exact (Array.all_iff_forall.mp hall) pos hlt ⟨Nat.zero_le _, hlt⟩

private theorem checkSub2Entry_sound {idx : ELRuleIndex} {hubs : Sub2Hubs} {sks : Array Nat}
    {a1 a2 b axIdx nw axPos : Nat}
    (hhubs : checkSub2Hubs1 idx hubs nw = true)
    (h1 : a1 < idx.sub2ByA1.size)
    (hmem : ((idx.sub2ByA1[a1]?).getD #[])[axPos]? = some (a2, b, axIdx))
    (hsks2 : (arrBinSearchNat sks a2).isSome = true)
    (hchk : checkSub2Entry idx hubs sks a1 = true) :
    (arrBinSearchNat sks b).isSome = true := by
  unfold checkSub2Entry at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    unfold checkSub2Hubs1 at hhubs
    have hh1 := (allRangePar_iff _ _ nw).mp hhubs a1 h1
    simp only [hcond.1.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh1
    have hpair := array_all_mem_of_getElem?_eq_some hh1 hmem
    obtain ⟨posA2, hbinA2⟩ := Option.isSome_iff_exists.mp hsks2
    have hrow := array_all_mem_of_getElem?_eq_some hchk (arrBinSearchNat_sound hbinA2)
    cases hmp : hubs.a1Map[packRelKey a1 a2]? with
    | none => rw [hmp] at hpair; cases hpair
    | some hits =>
      rw [hmp] at hpair hrow
      obtain ⟨i, hi, hb'⟩ := Array.any_eq_true.mp hpair
      have hres := array_all_mem_of_getElem?_eq_some hrow (Array.getElem?_eq_getElem hi)
      have heq : (hits[i]).1 = b := beq_iff_eq.mp hb'
      simpa [heq] using hres
  · have hres := array_all_mem_of_getElem?_eq_some hchk hmem
    simp only [hsks2, Bool.not_true, Bool.false_or] at hres
    exact hres

private theorem canonical_classHolds_iff {dm : DatatypeMap} {t : InternTable}
    {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom} {cert : ELCertState}
    (hv : InternValid t origAxs intAxs)
    (hlive0 : cert.isLive 0 = true)
    {u : { u : Nat // cert.isLive u = true }}
    (htopU : cert.hasSub u.val 0 = true)
    {cid : Nat} (hcid : cid < t.classes.size) :
    classHolds (canonicalInterpretation dm t cert hlive0) u (.named (t.clsName cid)) ↔
      cert.hasSub u.val cid = true := by
  simp only [classHolds, canonicalInterpretation]
  by_cases h0 : cid = 0
  · subst h0
    simp only [hv.clsName_zero, ↓reduceIte, true_iff]
    exact htopU
  · by_cases h1 : cid = 1
    · subst h1
      have hne : nothing ≠ thing := by decide
      simp only [hv.clsName_one, hne, ↓reduceIte, false_iff]
      have hlive := u.property
      simp only [ELCertState.isLive, Bool.and_eq_true, Bool.not_eq_true'] at hlive
      rw [hlive.2]; exact Bool.false_ne_true
    · have hneT : t.clsName cid ≠ thing := fun he =>
        h0 (hv.clsName_inj hcid (by omega : 0 < t.classes.size) (he.trans hv.clsName_zero.symm))
      have hneN : t.clsName cid ≠ nothing := fun he =>
        h1 (hv.clsName_inj hcid (by omega : 1 < t.classes.size) (he.trans hv.clsName_one.symm))
      simp only [hneT, hneN, ↓reduceIte, hv.clsInv cid hcid]

private theorem canonical_roleHolds_iff {dm : DatatypeMap} {t : InternTable}
    {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom} {cert : ELCertState}
    (hv : InternValid t origAxs intAxs)
    (hlive0 : cert.isLive 0 = true)
    {u v : (canonicalInterpretation dm t cert hlive0).Object}
    {rid : Nat} (hge : 2 ≤ rid) (hlt : rid < t.roles.size) :
    objectHolds (canonicalInterpretation dm t cert hlive0) (.named (t.roleName rid)) u v ↔
      cert.hasRel rid u.val v.val = true := by
  simp only [objectHolds, canonicalInterpretation]
  have hr0 : t.roleName 0 = topObjectProperty := by simp [InternTable.roleName, hv.role0]
  have hr1 : t.roleName 1 = bottomObjectProperty := by simp [InternTable.roleName, hv.role1]
  have hneT : t.roleName rid ≠ topObjectProperty := fun he => by
    have := hv.roleName_inj hlt (by omega : 0 < t.roles.size) (he.trans hr0.symm); omega
  have hneB : t.roleName rid ≠ bottomObjectProperty := fun he => by
    have := hv.roleName_inj hlt (by omega : 1 < t.roles.size) (he.trans hr1.symm); omega
  simp only [hneT, hneB, ↓reduceIte, hv.roleInv rid hlt]

theorem checkCanonicalModel_sound {dm : DatatypeMap}
    {t : InternTable} {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom}
    {idx : ELRuleIndex} {cert : ELCertState} {nw : Nat}
    (hv : InternValid t origAxs intAxs)
    (hidx : checkRuleIndex intAxs idx nw = true)
    (hmod : checkCanonicalModel t idx cert nw = true) :
    ∃ hlive0 : cert.isLive 0 = true,
      satisfies (canonicalInterpretation dm t cert hlive0) (elOntology origAxs.toList) ∧
      (∀ u, cert.isLive u = true → cert.hasSub u u = true ∧ cert.hasSub u 0 = true) := by
  unfold checkCanonicalModel at hmod
  dsimp only at hmod
  simp only [Bool.and_eq_true, beq_iff_eq] at hmod
  obtain ⟨⟨⟨⟨⟨hnc, hsubSz⟩, hrelSz⟩, hlive0⟩, hhubs⟩, hallU⟩ := hmod
  simp only [allRangePar_iff] at hallU
  unfold checkRuleIndex at hidx
  simp only [Bool.and_eq_true, beq_iff_eq] at hidx
  obtain ⟨hposSz, hallAx⟩ := hidx
  simp only [allRangePar_iff] at hallAx
  have hliveProps : ∀ u, cert.isLive u = true →
      u < t.classes.size ∧
      cert.hasSub u u = true ∧
      cert.hasSub u 0 = true ∧
      (match cert.subKeys[u]? with
       | some sks =>
         sks.all (fun a =>
           ((idx.sub1ByA[a]?).getD #[]).all (fun (b, _) => (arrBinSearchNat sks b).isSome) &&
           checkSub2Entry idx
             (buildSub2Hubs idx (idx.numClasses < 4294967296 && idx.numRoles < 4294967296))
             sks a &&
           ((idx.existRByA[a]?).getD #[]).all (fun (r, b, _) => cert.isLive b && cert.hasRel r u b && cert.hasSub b b))
       | none => false) = true ∧
      (match cert.relKeys[u]? with
       | some rks =>
         rks.all (fun (r, v) =>
           if !cert.isLive v then true
           else
             ((idx.roleSubByR[r]?).getD #[]).all (fun (s, _) => cert.hasRel s u v) &&
             (!idx.existLRoles.getD r false ||
               match cert.subKeys[v]? with
               | some sksV =>
                 sksV.all fun a =>
                   ((idx.existLByA[a]?).getD #[]).all (fun (r', b, _) => r' != r || cert.hasSub u b)
               | none => false) &&
             ((idx.chainByR1[r]?).getD #[]).all (fun (r2, s, _) =>
               match cert.relKeys[v]? with
               | some rksV =>
                 rksV.all fun (r', w) =>
                   !(r' == r2 && cert.isLive w) || cert.hasRel s u w
               | none => false))
       | none => false) = true ∧
      idx.reflRoles.all (fun (r, _) => cert.hasRel r u u) = true := by
    intro u hlu
    have hult : u < t.classes.size := by
      simp only [ELCertState.isLive, Bool.and_eq_true, decide_eq_true_eq] at hlu
      omega
    have hu := hallU u hult
    simp only [hlu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hu
    exact ⟨hult, hu.1.1.1.1, hu.1.1.1.2, hu.1.1.2, hu.1.2, hu.2⟩
  refine ⟨hlive0, fun ax hax => ?_, fun u hlu => ⟨(hliveProps u hlu).2.1, (hliveProps u hlu).2.2.1⟩⟩
  obtain ⟨oa, hoa, rfl⟩ := List.mem_map.mp hax
  obtain ⟨axIdx, haxLt', rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hoa)
  have haxLt : axIdx < intAxs.size := hv.sizeEq.symm ▸ haxLt'
  obtain ⟨ia, oa', hgi, hgo, hmatch, hbnd⟩ := hv.axMatch axIdx haxLt
  rw [Array.getElem?_eq_getElem haxLt'] at hgo; cases hgo
  rw [← hmatch]
  have hidxAx := hallAx axIdx haxLt
  have hposLt : axIdx < idx.axPos.size := hposSz.symm ▸ haxLt
  rw [hgi, Array.getElem?_eq_getElem hposLt] at hidxAx
  cases ia with
  | sub1 a b =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [beq_iff_eq] at hidxAx
    intro u hu
    have hp := hliveProps u.val u.property
    rw [canonical_classHolds_iff hv hlive0 hp.2.2.1 hbnd.1] at hu
    rw [canonical_classHolds_iff hv hlive0 hp.2.2.1 hbnd.2]
    have hsm := hp.2.2.2.1
    have hsuLt : u.val < cert.subKeys.size := hsubSz.symm ▸ hp.1
    rw [Array.getElem?_eq_getElem hsuLt] at hsm
    simp only [ELCertState.hasSub, Array.getElem?_eq_getElem hsuLt] at hu
    obtain ⟨posA, hbinA⟩ := Option.isSome_iff_exists.mp hu
    have hkeyA := array_all_mem_of_getElem?_eq_some hsm (arrBinSearchNat_sound hbinA)
    simp only [Bool.and_eq_true] at hkeyA
    cases hbk : idx.sub1ByA[a]? with
    | none => rw [hbk] at hidxAx; cases hidxAx
    | some bk =>
      rw [hbk, Option.bind_some] at hidxAx
      rw [hbk, Option.getD_some] at hkeyA
      have hres := array_all_mem_of_getElem?_eq_some hkeyA.1.1 hidxAx
      simpa [ELCertState.hasSub, Array.getElem?_eq_getElem hsuLt] using hres
  | sub2 a1 a2 b =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [beq_iff_eq] at hidxAx
    intro u ⟨hu1, hu2⟩
    have hp := hliveProps u.val u.property
    rw [canonical_classHolds_iff hv hlive0 hp.2.2.1 hbnd.1.1] at hu1
    rw [canonical_classHolds_iff hv hlive0 hp.2.2.1 hbnd.1.2] at hu2
    rw [canonical_classHolds_iff hv hlive0 hp.2.2.1 hbnd.2]
    have hsm := hp.2.2.2.1
    have hsuLt : u.val < cert.subKeys.size := hsubSz.symm ▸ hp.1
    rw [Array.getElem?_eq_getElem hsuLt] at hsm
    simp only [ELCertState.hasSub, Array.getElem?_eq_getElem hsuLt] at hu1
    obtain ⟨posA1, hbinA1⟩ := Option.isSome_iff_exists.mp hu1
    have hkeyA1 := array_all_mem_of_getElem?_eq_some hsm (arrBinSearchNat_sound hbinA1)
    simp only [Bool.and_eq_true] at hkeyA1
    cases hbk : idx.sub2ByA1[a1]? with
    | none => rw [hbk] at hidxAx; cases hidxAx
    | some bk =>
      rw [hbk, Option.bind_some] at hidxAx
      have hltA1 : a1 < idx.sub2ByA1.size := Classical.byContradiction fun hge => by
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hbk; cases hbk
      simp only [ELCertState.hasSub, Array.getElem?_eq_getElem hsuLt] at hu2 ⊢
      exact checkSub2Entry_sound hhubs hltA1 (by rw [hbk, Option.getD_some]; exact hidxAx) hu2
        hkeyA1.1.2
  | existR a r b =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [beq_iff_eq] at hidxAx
    intro u hu
    have hp := hliveProps u.val u.property
    rw [canonical_classHolds_iff hv hlive0 hp.2.2.1 hbnd.1.1.1] at hu
    have hsm := hp.2.2.2.1
    have hsuLt : u.val < cert.subKeys.size := hsubSz.symm ▸ hp.1
    rw [Array.getElem?_eq_getElem hsuLt] at hsm
    simp only [ELCertState.hasSub, Array.getElem?_eq_getElem hsuLt] at hu
    obtain ⟨posA, hbinA⟩ := Option.isSome_iff_exists.mp hu
    have hkeyA := array_all_mem_of_getElem?_eq_some hsm (arrBinSearchNat_sound hbinA)
    simp only [Bool.and_eq_true] at hkeyA
    cases hbk : idx.existRByA[a]? with
    | none => rw [hbk] at hidxAx; cases hidxAx
    | some bk =>
      rw [hbk, Option.bind_some] at hidxAx
      rw [hbk, Option.getD_some] at hkeyA
      have hres := array_all_mem_of_getElem?_eq_some hkeyA.2 hidxAx
      simp only [Bool.and_eq_true] at hres
      obtain ⟨⟨hliveB, hrelB⟩, hsubBB⟩ := hres
      have hpb := hliveProps b hliveB
      refine ⟨⟨b, hliveB⟩, ?_, ?_⟩
      · exact (canonical_roleHolds_iff hv hlive0 hbnd.1.1.2 hbnd.1.2).mpr hrelB
      · exact (canonical_classHolds_iff hv hlive0 hpb.2.2.1 hbnd.2).mpr hsubBB
  | existL r a b =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [Bool.and_eq_true, beq_iff_eq] at hidxAx
    obtain ⟨hmemR, hposL⟩ := hidxAx
    intro u ⟨v, hruv, hav⟩
    have hpu := hliveProps u.val u.property
    have hpv := hliveProps v.val v.property
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1.1.1 hbnd.1.1.2] at hruv
    rw [canonical_classHolds_iff (dm := dm) hv hlive0 hpv.2.2.1 hbnd.1.2] at hav
    rw [canonical_classHolds_iff (dm := dm) hv hlive0 hpu.2.2.1 hbnd.2]
    have hrm := hpu.2.2.2.2.1
    have hruLt : u.val < cert.relKeys.size := hrelSz.symm ▸ hpu.1
    rw [Array.getElem?_eq_getElem hruLt] at hrm
    simp only [ELCertState.hasRel, Array.getElem?_eq_getElem hruLt] at hruv
    obtain ⟨posRV, hbinRV⟩ := Option.isSome_iff_exists.mp hruv
    have hkeyRV := array_all_mem_of_getElem?_eq_some hrm (arrBinSearchPair_sound hbinRV)
    simp only [v.property, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, hmemR, Bool.false_or] at hkeyRV
    have hsmV := hkeyRV.1.2
    have hsvLt : v.val < cert.subKeys.size := hsubSz.symm ▸ hpv.1
    rw [Array.getElem?_eq_getElem hsvLt] at hsmV
    simp only [ELCertState.hasSub, Array.getElem?_eq_getElem hsvLt] at hav
    obtain ⟨posA, hbinA⟩ := Option.isSome_iff_exists.mp hav
    have hkeyA := array_all_mem_of_getElem?_eq_some hsmV (arrBinSearchNat_sound hbinA)
    cases hbk : idx.existLByA[a]? with
    | none => rw [hbk] at hposL; cases hposL
    | some bk =>
      rw [hbk, Option.bind_some] at hposL
      rw [hbk, Option.getD_some] at hkeyA
      have hres := array_all_mem_of_getElem?_eq_some hkeyA hposL
      simpa using hres
  | roleSub r s =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [beq_iff_eq] at hidxAx
    intro u v hruv
    have hpu := hliveProps u.val u.property
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1.1.1 hbnd.1.1.2] at hruv
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1.2 hbnd.2]
    have hrm := hpu.2.2.2.2.1
    have hruLt : u.val < cert.relKeys.size := hrelSz.symm ▸ hpu.1
    rw [Array.getElem?_eq_getElem hruLt] at hrm
    simp only [ELCertState.hasRel, Array.getElem?_eq_getElem hruLt] at hruv
    obtain ⟨posRV, hbinRV⟩ := Option.isSome_iff_exists.mp hruv
    have hkeyRV := array_all_mem_of_getElem?_eq_some hrm (arrBinSearchPair_sound hbinRV)
    simp only [v.property, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hkeyRV
    cases hbk : idx.roleSubByR[r]? with
    | none => rw [hbk] at hidxAx; cases hidxAx
    | some bk =>
      rw [hbk, Option.bind_some] at hidxAx
      rw [hbk, Option.getD_some] at hkeyRV
      have hres := array_all_mem_of_getElem?_eq_some hkeyRV.1.1 hidxAx
      exact hres
  | roleChain r1 r2 s =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [beq_iff_eq] at hidxAx
    intro u z ⟨v, huv, w, hvw, hzw⟩
    subst hzw
    have hpu := hliveProps u.val u.property
    have hpv := hliveProps v.val v.property
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1.1.1.1.1 hbnd.1.1.1.1.2] at huv
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1.1.1.2 hbnd.1.1.2] at hvw
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1.2 hbnd.2]
    have hrm := hpu.2.2.2.2.1
    have hruLt : u.val < cert.relKeys.size := hrelSz.symm ▸ hpu.1
    rw [Array.getElem?_eq_getElem hruLt] at hrm
    simp only [ELCertState.hasRel, Array.getElem?_eq_getElem hruLt] at huv
    obtain ⟨posRV, hbinRV⟩ := Option.isSome_iff_exists.mp huv
    have hkeyRV := array_all_mem_of_getElem?_eq_some hrm (arrBinSearchPair_sound hbinRV)
    simp only [v.property, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hkeyRV
    cases hbk : idx.chainByR1[r1]? with
    | none => rw [hbk] at hidxAx; cases hidxAx
    | some bk =>
      rw [hbk, Option.bind_some] at hidxAx
      rw [hbk, Option.getD_some] at hkeyRV
      have hch := array_all_mem_of_getElem?_eq_some hkeyRV.2 hidxAx
      have hrvLt : v.val < cert.relKeys.size := hrelSz.symm ▸ hpv.1
      rw [Array.getElem?_eq_getElem hrvLt] at hch
      simp only [ELCertState.hasRel, Array.getElem?_eq_getElem hrvLt] at hvw
      obtain ⟨posVW, hbinVW⟩ := Option.isSome_iff_exists.mp hvw
      have hres := array_all_mem_of_getElem?_eq_some hch (arrBinSearchPair_sound hbinVW)
      simp only [beq_self_eq_true, w.property, Bool.and_self, Bool.not_true, Bool.false_or] at hres
      exact hres
  | roleRefl r =>
    simp only [IntELAxiom.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    simp only [beq_iff_eq] at hidxAx
    intro u
    have hpu := hliveProps u.val u.property
    rw [canonical_roleHolds_iff (dm := dm) hv hlive0 hbnd.1 hbnd.2]
    have hres := array_all_mem_of_getElem?_eq_some hpu.2.2.2.2.2 hidxAx
    exact hres

theorem checkCanonicalModel_counter_sub {dm : DatatypeMap}
    {t : InternTable} {origAxs : Array ELAxiom} {intAxs : Array IntELAxiom}
    {idx : ELRuleIndex} {cert : ELCertState} {nw a b : Nat}
    (hv : InternValid t origAxs intAxs)
    (hidx : checkRuleIndex intAxs idx nw = true)
    (hmod : checkCanonicalModel t idx cert nw = true)
    (hliveA : cert.isLive a = true)
    (hbLt : b < t.classes.size)
    (hnot : cert.hasSub a b = false) :
    ¬ Entails dm (elOntology origAxs.toList)
      [.subClassOf (.named (t.clsName a)) (.named (t.clsName b))] := by
  obtain ⟨hlive0, hsat, hself⟩ := checkCanonicalModel_sound (dm := dm) hv hidx hmod
  obtain ⟨haa, ha0⟩ := hself a hliveA
  have haLt : a < t.classes.size := by
    unfold checkCanonicalModel at hmod
    dsimp only at hmod
    simp only [Bool.and_eq_true, beq_iff_eq] at hmod
    simp only [ELCertState.isLive, Bool.and_eq_true, decide_eq_true_eq] at hliveA
    omega
  intro hent
  obtain ⟨_, hq⟩ := hent (canonicalInterpretation dm t cert hlive0) (satisfies_models hsat)
  have hsub := hq _ (List.mem_singleton_self _) ⟨a, hliveA⟩
  have hha : classHolds (canonicalInterpretation dm t cert hlive0) ⟨a, hliveA⟩ (.named (t.clsName a)) :=
    (canonical_classHolds_iff (dm := dm) hv hlive0 ha0 haLt).mpr haa
  have hhb : cert.hasSub a b = true :=
    (canonical_classHolds_iff (dm := dm) hv hlive0 ha0 hbLt).mp (hsub hha)
  rw [hnot] at hhb
  exact Bool.false_ne_true hhb

private theorem certExact_of_checks {dm : DatatypeMap} {axs : List ELAxiom} {t : InternTable}
    {intAxs : Array IntELAxiom} {idx : ELRuleIndex} {cert : ELCertState} {nw : Nat}
    (hv : InternValid t axs.toArray intAxs) (hri : checkRuleIndex intAxs idx nw = true)
    (hcs : checkCertSound intAxs cert nw = true)
    (hcm : checkCanonicalModel t idx cert nw = true) : CertExact dm axs t cert := by
  have horig : axs.toArray.toList = axs := by simp
  have hncEq : cert.numClasses = t.classes.size := by
    unfold checkCanonicalModel at hcm
    dsimp only at hcm
    simp only [Bool.and_eq_true, beq_iff_eq] at hcm
    exact hcm.1.1.1.1.1
  have hname : ∀ {ic : Nat} {c : IRI}, t.classes[ic]? = some c →
      ic < t.classes.size ∧ t.clsName ic = c := fun {ic c} h =>
    ⟨(Array.getElem?_eq_some_iff.mp h).1, by simp [InternTable.clsName, h]⟩
  have hlive : ∀ {ic}, ic < t.classes.size → cert.hasSub ic 1 = false → cert.isLive ic = true :=
    fun h hs => by simp [ELCertState.isLive, hncEq, h, hs]
  obtain ⟨hlive0, hsat0, _⟩ := checkCanonicalModel_sound (dm := dm) hv hri hcm
  refine ⟨?_, fun {ic c} h => ?_, fun {ic c} h => ?_, fun {ia ib a b} ha hb hbot => ?_⟩
  · have := satisfies_models hsat0
    rw [horig] at this
    exact ⟨_, this⟩
  · obtain ⟨hlt, rfl⟩ := hname h
    exact hv.clsInv ic hlt
  · obtain ⟨hlt, rfl⟩ := hname h
    constructor
    · intro hs
      have he := checkCertSound_entails_sub (dm := dm) hv hcs hs
      rwa [horig, hv.clsName_one] at he
    · intro hent
      cases hs : cert.hasSub ic 1 with
      | true => rfl
      | false =>
        have hcnt := checkCanonicalModel_counter_sub (dm := dm) hv hri hcm (hlive hlt hs)
          (Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.nc_ge) hs
        rw [horig, hv.clsName_one] at hcnt
        exact absurd hent hcnt
  · obtain ⟨hla, rfl⟩ := hname ha
    obtain ⟨hlb, rfl⟩ := hname hb
    constructor
    · intro hs
      have he := checkCertSound_entails_sub (dm := dm) hv hcs hs
      rwa [horig] at he
    · intro hent
      cases hs : cert.hasSub ia ib with
      | true => rfl
      | false =>
        have hcnt := checkCanonicalModel_counter_sub (dm := dm) hv hri hcm (hlive hla hbot) hlb hs
        rw [horig] at hcnt
        exact absurd hent hcnt

private theorem checkSubKeys_spec {cert : ELCertState} {nw : Nat}
    (h : checkSubKeys cert nw = true) (x : Nat) :
    (cert.subKeys.getD x #[]).toList.Nodup ∧
      ∀ b, b ∈ (cert.subKeys.getD x #[]).toList ↔ cert.hasSub x b = true := by
  by_cases hx : x < cert.subKeys.size
  · have hk := (allRangePar_iff _ _ _).mp h x hx
    dsimp only at hk
    rw [allRangeSeq_iff] at hk
    unfold ELCertState.hasSub
    rw [Array.getElem?_eq_getElem hx]
    rw [show cert.subKeys.getD x #[] = cert.subKeys[x] by simp [Array.getD, hx]] at hk ⊢
    generalize cert.subKeys[x] = ks at hk ⊢
    have hk' : ∀ i (hi : i < ks.size), arrBinSearchNat ks ks[i] = some i := fun i hi => by
      have := hk i (Nat.zero_le _) hi
      rw [show ks.getD i 0 = ks[i] by simp [Array.getD, hi]] at this
      exact eq_of_beq this
    constructor
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hij heq
      simp only [Array.length_toList] at hi hj
      simp only [Array.getElem_toList] at heq
      have h1 := hk' i hi
      rw [heq, hk' j hj] at h1
      cases h1
      exact Nat.lt_irrefl _ hij
    · intro b
      constructor
      · intro hb
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
        simp [hk' i hi]
      · intro hb
        obtain ⟨pos, hp⟩ := Option.isSome_iff_exists.mp hb
        exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? (arrBinSearchNat_sound hp))
  · unfold ELCertState.hasSub
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hx)]
    simp [Array.getD, hx]

private theorem compactWithIds_correct {dm : DatatypeMap} {axs : List ELAxiom} {t : InternTable}
    {cert : ELCertState} {NC : List IRI} {ids index : Array Nat} {linear : Bool} {nw : Nat}
    {h : CompactELHierarchy} (hc : CertExact dm axs t cert)
    (hh : compactWithIds t cert NC ids index linear nw = some h) : CompactOf dm axs t NC h := by
  unfold compactWithIds at hh
  dsimp only at hh
  split at hh; · cases hh
  rename_i hids
  split at hh; · cases hh
  rename_i hkeys
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq,
    allRangePar_iff] at hids hkeys
  obtain ⟨hsz, hids⟩ := hids
  have hsz : ids.size = NC.length := by simpa using hsz
  simp only [Option.some.injEq] at hh
  have hkeys := checkSubKeys_spec hkeys
  have hid : ∀ i, i < NC.length → t.classes[ids.getD i 0]? = some (NC.getD i thing) ∧
      outOf ids index linear (ids.getD i 0) = some i := by
    intro i hi
    have := hids i (by simpa using hi)
    rw [List.getElem?_toArray, List.getElem?_eq_getElem hi] at this
    cases hx : ids[i]? with
    | none => rw [hx] at this; cases this
    | some cid =>
      rw [hx] at this
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      rw [Array.getD_eq_getD_getElem?, hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact this
  have hout : ∀ b j, outOf ids index linear b = some j → ids[j]? = some b := by
    intro b j hb
    unfold outOf at hb
    dsimp only at hb
    generalize (if linear = true then b - 2 else index.getD b ids.size) = k at hb
    split at hb
    · rename_i hk; cases hb; exact eq_of_beq hk
    · cases hb
  have hbot : ∀ i, i < NC.length → (cert.hasSub (ids.getD i 0) 1 = true ↔
      UnsatAt dm (elOntology axs) NC i) := fun i hi => hc.unsat (hid i hi).1
  have hsub : ∀ i j, i < NC.length → j < NC.length → ¬ UnsatAt dm (elOntology axs) NC i →
      (cert.hasSub (ids.getD i 0) (ids.getD j 0) = true ↔ SubAt dm (elOntology axs) NC i j) :=
    fun i j hi hj hu => hc.sub (hid i hi).1 (hid j hj).1
      (Bool.eq_false_iff.mpr fun h => hu ((hbot i hi).mp h))
  have hNC : NC.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have h1 := hc.id_of_get (hid i hi).1
    have h2 := hc.id_of_get (hid j hj).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h2
    simp only [Option.getD_some] at h1 h2
    rw [heq, h2] at h1
    have h3 := (hid i hi).2
    rw [← Option.some.inj h1, (hid j hj).2] at h3
    cases h3
    exact Nat.lt_irrefl _ hij
  subst hh
  refine ⟨rfl, taxonomyOf_correct hc.sat hNC hbot ?_ ?_ hsub, fun i hi => (hid i hi).1⟩
  · intro i hi hu j
    rw [Array.toList_filterMap, List.mem_filterMap]
    constructor
    · rintro ⟨b, hb, hj⟩
      have hb := ((hkeys _).2 b).mp hb
      have hjb := hout b j hj
      have hjn : j < NC.length := hsz ▸ (Array.getElem?_eq_some_iff.mp hjb).1
      refine ⟨hjn, (hsub i j hi hjn hu).mp ?_⟩
      rwa [Array.getD_eq_getD_getElem? (i := j), hjb]
    · rintro ⟨hj, he⟩
      exact ⟨_, ((hkeys _).2 _).mpr ((hsub i j hi hj hu).mpr he), (hid j hj).2⟩
  · intro i _ _
    rw [Array.toList_filterMap, List.Nodup, List.pairwise_filterMap]
    refine (hkeys _).1.imp fun {b b'} hne j hj j' hj' heq => ?_
    subst heq
    have h1 := hout b j hj
    rw [hout b' j hj'] at h1
    exact hne (Option.some.inj h1).symm

private theorem compactOfCert_correct {dm : DatatypeMap} {axs : List ELAxiom} {t : InternTable}
    {cert : ELCertState} {NC : List IRI} {nw : Nat} {h : CompactELHierarchy}
    (hc : CertExact dm axs t cert) (hh : compactOfCert t cert NC nw = some h) :
    CompactOf dm axs t NC h := by
  unfold compactOfCert at hh
  dsimp only at hh
  split at hh <;> exact compactWithIds_correct hc hh

/-- **`classifyParallelELCore` is sound and complete** over every datatype map: the compact
    hierarchy is exact for `axs`, and when it is consistent the certificate decides every
    interned class. -/
theorem classifyParallelELCore_correct {dm : DatatypeMap}
    {axs : List ELAxiom} {namedClasses : List IRI} {numWorkers : Nat}
    {t : InternTable} {cert : ELCertState} {h : CompactELHierarchy}
    (hcls : classifyParallelELCore axs namedClasses numWorkers = some (t, cert, h)) :
    CompactCorrect dm (elOntology axs) namedClasses h ∧
    (h.consistent = true → CertExact dm axs t cert ∧ CompactOf dm axs t namedClasses h) := by
  unfold classifyParallelELCore at hcls
  dsimp only at hcls
  generalize buildInternTable axs.toArray namedClasses = pair at hcls
  obtain ⟨t0, intAxs⟩ := pair
  dsimp only at hcls
  split at hcls; · cases hcls
  rename_i hci
  split at hcls; · cases hcls
  rename_i hri
  split at hcls; · cases hcls
  rename_i hcs
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hci hri hcs
  have hv := checkInternTable_valid hci
  split at hcls
  · rename_i hbot
    simp only [Option.some.injEq, Prod.mk.injEq] at hcls
    obtain ⟨rfl, rfl, rfl⟩ := hcls
    have hinc := checkCertSound_inconsistent (dm := dm) hv hcs hbot
    rw [show axs.toArray.toList = axs by simp] at hinc
    exact ⟨.inconsistent hinc, fun hc => by cases hc⟩
  · split at hcls; · cases hcls
    rename_i hcm
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hcm
    obtain ⟨h', hh, heq⟩ := Option.map_eq_some_iff.mp hcls
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hx := certExact_of_checks (dm := dm) hv hri hcs hcm
    have ho := compactOfCert_correct hx hh
    exact ⟨ho.correct, fun _ => ⟨hx, ho⟩⟩

/-- The same as the decision `cert.decidesSub` makes for every pair of named classes. -/
theorem classifyParallelELCore_sound_complete {dm : DatatypeMap}
    {axs : List ELAxiom} {namedClasses : List IRI} {numWorkers : Nat}
    {t : InternTable} {cert : ELCertState} {h : CompactELHierarchy}
    (hcls : classifyParallelELCore axs namedClasses numWorkers = some (t, cert, h)) :
    (h.consistent = false → ¬ Satisfiable dm (elOntology axs)) ∧
    (h.consistent = true →
      Satisfiable dm (elOntology axs) ∧
      (∀ c ∈ namedClasses,
        ∃ ic, ic < t.classes.size ∧ t.clsName ic = c ∧ t.classId[c]? = some ic ∧
          (cert.hasSub ic 1 = true ↔
            Entails dm (elOntology axs) [.subClassOf (.named c) (.named nothing)])) ∧
      (∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
        ∃ bRes, cert.decidesSub t a b = some bRes ∧
          (bRes = true ↔ Entails dm (elOntology axs) [.subClassOf (.named a) (.named b)]))) := by
  obtain ⟨hcorr, hcons⟩ := classifyParallelELCore_correct (dm := dm) hcls
  refine ⟨fun h0 => (hcorr.2.1 h0).1, fun h1 => ?_⟩
  obtain ⟨hx, ho⟩ := hcons h1
  have hget : ∀ c ∈ namedClasses, ∃ ic : Nat, t.classes[ic]? = some c := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    refine ⟨_, (ho.ids i hi).trans ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  refine ⟨hx.sat, fun c hc => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨ic, h⟩ := hget c hc
    exact ⟨ic, (Array.getElem?_eq_some_iff.mp h).1, by simp [InternTable.clsName, h],
      hx.id_of_get h, hx.unsat h⟩
  · obtain ⟨ia, ha⟩ := hget a ha
    obtain ⟨ib, hb⟩ := hget b hb
    unfold ELCertState.decidesSub
    rw [hx.id_of_get ha, hx.id_of_get hb]
    cases hs : cert.hasSub ia 1 with
    | true => exact ⟨true, by simp [hs], by simpa using entails_sub_of_unsat b ((hx.unsat ha).mp hs)⟩
    | false => exact ⟨cert.hasSub ia ib, by simp [hs], hx.sub ha hb hs⟩

private theorem goUnsat_mem_iff {t : InternTable} {cert : ELCertState}
    {rem unsat : List IRI}
    (h : extractHierarchyLists.goUnsat t cert rem = some unsat) :
    ∀ c, c ∈ unsat ↔ c ∈ rem ∧ ∃ ic, t.classId[c]? = some ic ∧ cert.hasSub ic 1 = true := by
  induction rem generalizing unsat with
  | nil =>
    simp only [extractHierarchyLists.goUnsat, Option.some.injEq] at h; subst h
    intro c; simp
  | cons x rest ih =>
    simp only [extractHierarchyLists.goUnsat] at h
    cases hx : t.classId[x]? with
    | none => rw [hx] at h; cases h
    | some ix =>
      rw [hx] at h
      obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih' := ih htl
      intro c
      cases hbot : cert.hasSub ix 1 with
      | true =>
        simp only [↓reduceIte, List.mem_cons, ih']
        constructor
        · rintro (rfl | ⟨hc, hres⟩)
          · exact ⟨Or.inl rfl, ix, hx, hbot⟩
          · exact ⟨Or.inr hc, hres⟩
        · rintro ⟨rfl | hc, ic, hic, hsb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hc, ic, hic, hsb⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih', List.mem_cons]
        constructor
        · rintro ⟨hc, hres⟩; exact ⟨Or.inr hc, hres⟩
        · rintro ⟨rfl | hc, ic, hic, hsb⟩
          · rw [hx] at hic; cases hic; rw [hbot] at hsb; exact absurd hsb Bool.false_ne_true
          · exact ⟨hc, ic, hic, hsb⟩

private theorem idToNamed_mem_iff (t : InternTable) (namedClasses : List IRI) (ib : Nat) (b : IRI) :
    b ∈ ((Id.run do
      let mut mp : Std.HashMap Nat (List IRI) := {}
      for x in namedClasses do
        if let some ix := t.classId[x]? then
          mp := mp.alter ix fun
            | some xs => some (x :: xs)
            | none => some [x]
      return mp)[ib]?.getD []) ↔ b ∈ namedClasses ∧ t.classId[b]? = some ib := by
  -- Express via structural foldl invariant
  have hfold : ∀ (xs : List IRI) (mp : Std.HashMap Nat (List IRI)) (k : Nat) (v : IRI),
      v ∈ ((xs.foldl (fun (acc : Std.HashMap Nat (List IRI)) x =>
        match t.classId[x]? with
        | some ix => acc.alter ix fun
          | some ys => some (x :: ys)
          | none => some [x]
        | none => acc) mp)[k]?.getD []) ↔
      v ∈ (mp[k]?.getD []) ∨ (v ∈ xs ∧ t.classId[v]? = some k) := by
    intro xs
    induction xs with
    | nil =>
      intro mp k v; simp
    | cons x rest ih =>
      intro mp k v
      simp only [List.foldl_cons]
      let mp' := match t.classId[x]? with
        | some ix => mp.alter ix fun
          | some ys => some (x :: ys)
          | none => some [x]
        | none => mp
      rw [ih mp' k v]
      have hstep : v ∈ (mp'[k]?.getD []) ↔ v ∈ (mp[k]?.getD []) ∨ (v = x ∧ t.classId[x]? = some k) := by
        dsimp only [mp']
        cases hx : t.classId[x]? with
        | none => simp
        | some ix =>
          simp only [Std.HashMap.getElem?_alter]
          by_cases heq : ix == k
          · have hkeq : ix = k := beq_iff_eq.mp heq
            subst hkeq
            simp only [beq_self_eq_true, ↓reduceIte]
            cases hmp : mp[ix]? with
            | none => simp
            | some ys => simp [or_comm]
          · have hne : (ix == k) = false := Bool.eq_false_of_ne_true heq
            have hne' : ix ≠ k := fun h => heq (beq_iff_eq.mpr h)
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            constructor
            · exact Or.inl
            · rintro (hm | ⟨rfl, hcontra⟩)
              · exact hm
              · cases hcontra; exact absurd rfl hne'
      rw [hstep, List.mem_cons]
      constructor
      · rintro ((hm | ⟨rfl, hx⟩) | ⟨hr, hv⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨Or.inl rfl, hx⟩
        · exact Or.inr ⟨Or.inr hr, hv⟩
      · rintro (hm | ⟨rfl | hr, hv⟩)
        · exact Or.inl (Or.inl hm)
        · exact Or.inl (Or.inr ⟨rfl, hv⟩)
        · exact Or.inr ⟨hr, hv⟩
  have hrun : (Id.run do
      let mut mp : Std.HashMap Nat (List IRI) := {}
      for x in namedClasses do
        if let some ix := t.classId[x]? then
          mp := mp.alter ix fun
            | some xs => some (x :: xs)
            | none => some [x]
      return mp) =
    namedClasses.foldl (fun (acc : Std.HashMap Nat (List IRI)) x =>
      match t.classId[x]? with
      | some ix => acc.alter ix fun
        | some ys => some (x :: ys)
        | none => some [x]
      | none => acc) {} := by
    change List.forIn' _ _ _ = _
    -- Prove equality of `Id.run` loop and `foldl` by induction on `namedClasses`
    have go : ∀ (xs : List IRI) (mp : Std.HashMap Nat (List IRI)),
        (Id.run do
          let mut m := mp
          for x in xs do
            if let some ix := t.classId[x]? then
              m := m.alter ix fun
                | some ys => some (x :: ys)
                | none => some [x]
          return m) =
        xs.foldl (fun (acc : Std.HashMap Nat (List IRI)) x =>
          match t.classId[x]? with
          | some ix => acc.alter ix fun
            | some ys => some (x :: ys)
            | none => some [x]
          | none => acc) mp := by
      intro xs
      induction xs with
      | nil => intro mp; rfl
      | cons x rest ih =>
        intro mp
        cases hx : t.classId[x]? with
        | none =>
          simpa [Id.run, hx] using ih mp
        | some ix =>
          simpa [Id.run, hx] using ih (mp.alter ix fun | some ys => some (x :: ys) | none => some [x])
    exact go namedClasses {}
  rw [hrun]
  have hf := hfold namedClasses {} ib b
  simpa using hf

/-- Soundness & completeness theorem for `classifyParallelELToHierarchy` over arbitrary
    `DatatypeMap`, matching `classifyELSinglePass_sound_complete` with zero $O(N^2)$
    non-subsumption checking. -/
theorem classifyParallelELToHierarchy_sound_complete {dm : DatatypeMap}
    {axs : List ELAxiom} {namedClasses : List IRI} {numWorkers : Nat}
    {h : ClassHierarchy}
    (hcls : classifyParallelELToHierarchy axs namedClasses numWorkers = some h) :
    (h.consistent = false → ¬ Satisfiable dm (elOntology axs)) ∧
    (h.consistent = true →
      Satisfiable dm (elOntology axs) ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ Entails dm (elOntology axs) [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails dm (elOntology axs) [.subClassOf (.named a) (.named b)])) := by
  unfold classifyParallelELToHierarchy at hcls
  simp only [Option.bind_eq_some_iff] at hcls
  obtain ⟨⟨t, cert, ch⟩, hcore, hrest⟩ := hcls
  obtain ⟨hIncons, hCons⟩ := classifyParallelELCore_sound_complete (dm := dm) hcore
  cases hc : ch.consistent with
  | false =>
    simp only [hc, Bool.not_false, ↓reduceIte, Option.some.injEq] at hrest
    subst hrest
    exact ⟨fun _ => hIncons hc, fun hf => by cases hf⟩
  | true =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨⟨unsat, subs⟩, hext, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨hSat, hUnsatCore, hDecCore⟩ := hCons hc
    unfold extractHierarchyLists at hext
    dsimp only at hext
    have htr : allRangePar namedClasses.length (fun _ => true) 1 = true :=
      (allRangePar_iff _ _ _).mpr fun _ _ => rfl
    rw [htr] at hext
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.mk.injEq] at hext
    obtain ⟨unsat', hgu, subs', hgs, rfl, rfl⟩ := hext
    have hguIff := goUnsat_mem_iff hgu
    -- Helper lemma for `goSubs`
    let idToNamed : Std.HashMap Nat (List IRI) := Id.run do
      let mut mp : Std.HashMap Nat (List IRI) := {}
      for b in namedClasses do
        if let some ib := t.classId[b]? then
          mp := mp.alter ib fun
            | some xs => some (b :: xs)
            | none => some [b]
      return mp
    have hgoSubs : ∀ (rem : List IRI) (ss : List (IRI × IRI)),
        extractHierarchyLists.goSubs t cert idToNamed rem = some ss →
        ∀ a b, (a, b) ∈ ss ↔ (a ∈ rem ∧ b ∈ namedClasses ∧ cert.decidesSub t a b = some true) ∧
          ∀ ix, t.classId[a]? = some ix → cert.hasSub ix 1 = false := by
      intro rem
      induction rem with
      | nil =>
        intro ss hs a b
        simp only [extractHierarchyLists.goSubs, Option.some.injEq] at hs; subst hs
        simp
      | cons x rest ih =>
        intro ss hs a b
        simp only [extractHierarchyLists.goSubs] at hs
        cases hx : t.classId[x]? with
        | none => rw [hx] at hs; cases hs
        | some ix =>
          rw [hx] at hs
          cases hbot : cert.hasSub ix 1 with
          | true =>
            simp only [hbot, ↓reduceIte] at hs
            simp only [ih ss hs a b, List.mem_cons]
            constructor
            · rintro ⟨⟨ha, hb, hd⟩, hl⟩; exact ⟨⟨Or.inr ha, hb, hd⟩, hl⟩
            · rintro ⟨⟨rfl | ha, hb, hd⟩, hl⟩
              · have := hl ix hx; rw [hbot] at this; cases this
              · exact ⟨⟨ha, hb, hd⟩, hl⟩
          | false =>
            simp only [hbot, Bool.false_eq_true, ↓reduceIte] at hs
            cases hsm : cert.subKeys[ix]? with
            | none => rw [hsm] at hs; cases hs
            | some ks =>
              rw [hsm] at hs
              obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.mp hs
              have ih' := ih tl htl a b
              simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
                Prod.mk.injEq, ih', List.mem_cons]
              constructor
              · rintro (⟨ib, ⟨_, hhas⟩, b', hb', rfl, rfl⟩ | ⟨⟨ha, hb, hd⟩, hl⟩)
                · have hbMem := (idToNamed_mem_iff t namedClasses ib b').mp hb'
                  refine ⟨⟨Or.inl rfl, hbMem.1, by simp [ELCertState.decidesSub, hx, hbMem.2, hbot, hhas]⟩, ?_⟩
                  intro ix' h'; rw [hx] at h'; cases h'; exact hbot
                · exact ⟨⟨Or.inr ha, hb, hd⟩, hl⟩
              · rintro ⟨⟨rfl | ha, hb, hd⟩, hl⟩
                · unfold ELCertState.decidesSub at hd
                  rw [hx] at hd
                  cases hby : t.classId[b]? with
                  | none => rw [hby] at hd; cases hd
                  | some ib =>
                    rw [hby] at hd
                    simp only [hbot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
                    have hhas : cert.hasSub ix ib = true := hd
                    have hibMem : ib ∈ ks.toList := by
                      unfold ELCertState.hasSub at hhas
                      rw [hsm] at hhas
                      obtain ⟨pos, hbin⟩ := Option.isSome_iff_exists.mp hhas
                      have hpk := arrBinSearchNat_sound hbin
                      have hposLt : pos < ks.size := Classical.byContradiction fun hge => by
                        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpk; cases hpk
                      rw [Array.getElem?_eq_getElem hposLt] at hpk
                      exact (Option.some.inj hpk) ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hposLt)
                    have hbIn : b ∈ idToNamed[ib]?.getD [] :=
                      (idToNamed_mem_iff t namedClasses ib b).mpr ⟨hb, hby⟩
                    exact Or.inl ⟨ib, ⟨hibMem, hhas⟩, b, hbIn, rfl, rfl⟩
                · exact Or.inr ⟨⟨ha, hb, hd⟩, hl⟩
    have hsubs : ∀ a b, ((a, b) ∈ subs' ∨ a ∈ unsat' ∧ b ∈ namedClasses) ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ cert.decidesSub t a b = some true := by
      intro a b
      rw [hgoSubs namedClasses subs' hgs a b, hguIff a]
      constructor
      · rintro (h | ⟨⟨ha, ix, hx, hbot⟩, hb⟩)
        · exact h.1
        · obtain ⟨ib, _, _, hidb, _⟩ := hUnsatCore b hb
          exact ⟨ha, hb, by simp [ELCertState.decidesSub, hx, hidb, hbot]⟩
      · intro h
        obtain ⟨ix, _, _, hx, _⟩ := hUnsatCore a h.1
        cases hbot : cert.hasSub ix 1 with
        | true => exact .inr ⟨⟨h.1, ix, hx, hbot⟩, h.2.1⟩
        | false => exact .inl ⟨h, fun ix' h' => by rw [hx] at h'; cases h'; exact hbot⟩
    refine ⟨(fun hf => by cases hf), fun _ => ⟨hSat, ?_, ?_⟩⟩
    · intro c
      rw [hguIff c]
      constructor
      · rintro ⟨hc, ic, hic, hsb⟩
        obtain ⟨ic', _, _, hic', hiff⟩ := hUnsatCore c hc
        rw [hic] at hic'; cases hic'
        exact ⟨hc, hiff.mp hsb⟩
      · rintro ⟨hc, hent⟩
        obtain ⟨ic', _, _, hic', hiff⟩ := hUnsatCore c hc
        exact ⟨hc, ic', hic', hiff.mpr hent⟩
    · intro a b
      rw [Classification.ClassHierarchy.mem_subsumptions]
      dsimp only
      rw [hsubs a b]
      constructor
      · rintro ⟨ha, hb, hd⟩
        obtain ⟨bRes, hdec, hiff⟩ := hDecCore a ha b hb
        rw [hd] at hdec; cases hdec
        exact ⟨ha, hb, hiff.mp rfl⟩
      · rintro ⟨ha, hb, hent⟩
        obtain ⟨bRes, hdec, hiff⟩ := hDecCore a ha b hb
        exact ⟨ha, hb, by rw [hdec, hiff.mpr hent]⟩

#print axioms allRangePar_iff

#print axioms checkCertSound_entails_sub

#print axioms checkCertSound_inconsistent

#print axioms checkCanonicalModel_sound

#print axioms checkCanonicalModel_counter_sub

#print axioms classifyParallelELCore_correct

#print axioms classifyParallelELCore_sound_complete

#print axioms classifyParallelELToHierarchy_sound_complete

end Sabrina.OWL2.ParallelEL
