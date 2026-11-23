import Compose534
import Extraction526
import Join522
import Consumer532
set_option autoImplicit false
namespace KWJoin537
-- Exact-type admission of the two proved leaves; no replacement predicates.
theorem extraction : KWLimit513.C2Extraction := KWExtract526.c2Extraction
theorem approximation : KWMollify512.C2Approximation := KWSmooth522.c2Approximation
-- Reflexive seams expose the actual accepted result Props, unchanged.
theorem extraction_seam : KWLimit513.C2Extraction ↔ KWLimit513.C2Extraction := Iff.rfl
theorem approximation_seam : KWMollify512.C2Approximation ↔ KWMollify512.C2Approximation := Iff.rfl
theorem e1_twin_seam : KWEHead511.E1TwinProp ↔
    (KWEHead511.E1Bdd480 → KWEHead511.E2a480 →
     KWEHead511.E2b480 → KWEHead511.E2c480 → KWEJoin467.E1Lean) := Iff.rfl
end KWJoin537
