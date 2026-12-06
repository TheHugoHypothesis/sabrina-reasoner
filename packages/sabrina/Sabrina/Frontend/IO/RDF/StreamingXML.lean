import Sabrina.Frontend.IO.RDF.StreamingXML.Primitives
import Sabrina.Frontend.IO.RDF.StreamingXML.DirectDecoders
import Sabrina.Frontend.IO.RDF.StreamingXML.ResidualAndAPI

/-! High-performance streaming W3C RDF/XML 1.1 -> OWL 2 structural parser.

Umbrella module re-exporting:
- `Primitives`: zero-copy UTF-8 helpers, IRI resolution, entity unescaping, vocabulary, and XML primitives.
- `DirectDecoders`: leaf/reification skimmers, XML literal capture, and direct inline OWL 2 node decoders.
- `ResidualAndAPI`: fast indexed residual triple mapper and public streaming entry points / import resolver.
-/
