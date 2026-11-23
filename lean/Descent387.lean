import Norm370
/-! Job 387 (a): descent of `fmuNorm` along `ker TV` (first test). -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace KWFmu387
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wt_of_TV_zero (k : ℕ) (mu : ℝ) {g : MPt k → E} (hg : TV k E g = 0) : wt k mu g = 0 := by
  funext p; simp [wt, hg]

/-- (a) Descent lemma: adding an element of `ker TV` does not change `fmuNorm` (no carrier hypothesis). -/
theorem fmuNorm_add_ker (k : ℕ) (gamma mu : ℝ) (f : MPt k → E) {g : MPt k → E} (hg : TV k E g = 0) :
    fmuNorm k gamma mu (f + g) = fmuNorm k gamma mu f := by
  unfold fmuNorm; rw [wt_add, wt_of_TV_zero k mu hg, add_zero]

/-- (a) on the carrier: the card's literal form, `g ∈ ker TV ⊓ FmuSub`. -/
theorem fmuNorm_descent (k : ℕ) (gamma mu : ℝ) (f : MPt k → E) {g : MPt k → E}
    (hg : g ∈ LinearMap.ker (TV k E) ⊓ FmuSub k E gamma mu) :
    fmuNorm k gamma mu (f + g) = fmuNorm k gamma mu f :=
  fmuNorm_add_ker k gamma mu f (LinearMap.mem_ker.1 hg.1)

/-- Descent in difference form: representatives with equal `TV` have equal norm. -/
theorem fmuNorm_eq_of_TV_eq (k : ℕ) (gamma mu : ℝ) {f f' : MPt k → E} (h : TV k E f = TV k E f') :
    fmuNorm k gamma mu f = fmuNorm k gamma mu f' := by
  have e : f = f' + (f - f') := by abel
  rw [e, fmuNorm_add_ker k gamma mu f' (by rw [map_sub, h, sub_self])]

end KWFmu387
