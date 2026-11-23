/-
  mode-convergence-lean-029 — MODE-CONV-Lean.
  Lean certificate of the accepted written 027 modal passage on the ORIGINAL E085.

  A: universal same-radius all-integer-mode sign ⇒ original E085 sign.
  B: universal same-radius ZERO-mode sign ⇒ original E085 sign (m ≠ 0 supplied by accepted 108).

  Suppliers (accepted, whitelist): pairProj_core084, fejer_core084 (084);
  mode_pairProj086 (ProjectedModes086); fejer_energy086 (EnergyFinal086, Icc (-N) N with
  SQUARED triangular weights); fejer_energy_tendsto089 (EnergyFinal089, same sequence /
  core proof / r / hr); actual_nonzero_mode_energy_nonneg108 (NonzeroEnergy108).
  No new admission, cancellation, convergence or integrability premise.
-/
import IntegerFinal084
import ProjectedModes086
import EnergyFinal086
import EnergyFinal089
import NonzeroEnergy108

set_option autoImplicit false

noncomputable section

namespace KWModeConv029

open KWInteger084 KWEnergy085

/-- Premise of Theorem A: every integer mode at the SAME radius `r` has nonnegative energy. -/
def AllModeSign029 (r : ℝ) (hr : 0 < r) : Prop :=
  ∀ (m : ℤ) (p : Pair084) (hp : PairCore084 p), Mode084 m p r → 0 ≤ E085 p hp r hr

/-- Premise of Theorem B: every ZERO mode at the SAME radius `r` has nonnegative energy. -/
def ZeroModeSign029 (r : ℝ) (hr : 0 < r) : Prop :=
  ∀ (p : Pair084) (hp : PairCore084 p), Mode084 0 p r → 0 ≤ E085 p hp r hr

/-- Each Fejér approximant of the original pair has nonnegative energy under the A premise:
the accepted 086 identity writes it as a sum over `Icc (-N) N` of squared triangular weights
times projected-mode energies, each projected mode being core (084) and a genuine `m`-mode (086). -/
theorem fejer_energy_nonneg029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hA : AllModeSign029 r hr) (N : ℕ) :
    0 ≤ E085 (Fejer084 N q) (KWFinal084.fejer_core084 N q hq) r hr := by
  rw [KWFinal086.fejer_energy086 q hq N r hr]
  refine Finset.sum_nonneg ?_
  intro m _
  exact mul_nonneg (sq_nonneg _)
    (hA m (pairProj084 m q) (KWFinal084.pairProj_core084 m q hq)
      (KWProjMode086.mode_pairProj086 m q hq r))

/-- **Theorem A.** Universal same-radius all-integer-mode sign implies the original E085 sign,
by the accepted fixed-radius limit 089 of the same Fejér sequence (closed half-line). -/
theorem mode_passage_A029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hA : ∀ (m : ℤ) (p : Pair084) (hp : PairCore084 p),
      Mode084 m p r → 0 ≤ E085 p hp r hr) :
    0 ≤ E085 q hq r hr :=
  ge_of_tendsto' (KWFinal089.fejer_energy_tendsto089 q hq r hr)
    (fejer_energy_nonneg029 q hq r hr hA)

/-- The explicit m = 0 / m ≠ 0 split: the zero-mode premise plus accepted 108 give the A premise. -/
theorem allMode_of_zeroMode029 (r : ℝ) (hr : 0 < r) (hB : ZeroModeSign029 r hr) :
    AllModeSign029 r hr := by
  intro m p hp hm
  by_cases h0 : m = 0
  · subst h0
    exact hB p hp hm
  · exact KWNonzero108.actual_nonzero_mode_energy_nonneg108 m p hp r hr h0 hm

/-- **Theorem B.** Universal same-radius ZERO-mode sign implies the original E085 sign. -/
theorem mode_passage_B029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hB : ∀ (p : Pair084) (hp : PairCore084 p),
      Mode084 0 p r → 0 ≤ E085 p hp r hr) :
    0 ≤ E085 q hq r hr :=
  mode_passage_A029 q hq r hr (allMode_of_zeroMode029 r hr hB)

end KWModeConv029
