import Drop420
import Bridge416
import Meas393

/-!
# Job energy-stepc3-pknot-join-lean-439 (ENERGY-STEPC3-PKNOT-JOIN-Lean): the P_knot join

* (a) `knotOutMeas_ident`: the `KnotOutMeas` discharged by 393 is the binder of 402 `knotSmall083_of_PT392`
  (one constant, `KWEnergyStepC3SeamSmall379.KnotOutMeas`; `Iff.rfl`).
* (b) `P_knot_of_P7GradE_F405`: `P_knot d` from `ValidData d`, `ScalarData d`, `∃ M ≥ 0, F405 d M`, `P7GradE d`,
  `T5Higgs d`: 420 `P_knot_of_rows'` ∘ 420 `knotSmall083'_of_knotSmall083` ∘ 416 `knotSmall083_of_P7GradE`,
  with the `KnotOutMeas` binder discharged by 393 `knotOutMeas`.
* (c) `P_knot_of_PT392_F405`: the same with 402 `PT392 d` in place of `P7GradE d ∧ T5Higgs d`.
Pure composition; no new mathematics.  F405, P7GradE, T5Higgs, PT392 stay named (written-accepted upstream).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3PknotJoin439

open KWEnergyStepC3S10Lean298 KWEnergyStepC3AK083N361 KWEnergyStepC3SeamSmall379 KWEnergyStepC3PtDiff402
open KWEnergyStepC3F012Drop420 KWEnergyStepC3PT392Bridge416 KWEnergyStepC3KnotOutMeas393

/-- **Card (a)**: the 393 `KnotOutMeas` and the 402 binder `KnotOutMeas` are one constant. -/
theorem knotOutMeas_ident (p : ℝ) :
    KWEnergyStepC3SeamSmall379.KnotOutMeas p ↔ KWEnergyStepC3SeamSmall379.KnotOutMeas p := Iff.rfl

/-- 393 at both knot centres, in the exact binder type of 416/402. -/
theorem knotOutMeas_both (d : KWTargetApproximation.Data) :
    ∀ j : Fin 2, KnotOutMeas (KWTargetApproximation.center d j) := fun j => knotOutMeas_center d j

/-- **Card (b)**: `P_knot d` needs only `ValidData`, `ScalarData`, `∃ M ≥ 0, F405 d M`, `P7GradE`, `T5Higgs`. -/
theorem P_knot_of_P7GradE_F405 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (hM : ∃ M : ℝ, 0 ≤ M ∧ F405 d M) (h7 : P7GradE d) (h5 : T5Higgs d) :
    P_knot d :=
  P_knot_of_rows' d hd hs hM
    (knotSmall083'_of_knotSmall083 d (knotSmall083_of_P7GradE d h7 h5 (knotOutMeas_both d)))

/-- **Card (c)**: the variant with 402 `PT392 d` in place of `P7GradE d ∧ T5Higgs d`. -/
theorem P_knot_of_PT392_F405 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (hM : ∃ M : ℝ, 0 ≤ M ∧ F405 d M) (hPT : PT392 d) : P_knot d :=
  P_knot_of_rows' d hd hs hM (knotSmall083'_of_knotSmall083 d (knotSmall083_of_PT392 d hPT (knotOutMeas_both d)))

end KWEnergyStepC3PknotJoin439
