import Input3PositiveApproximation
import Input3OriginalBoundedClosure
import Fred371

open Set Filter KWTargetPerturbation KWXprimeU1
open KWFprime255 (Fprime)
open Input3ModeCommutation (Fchart)
open MWLitLprimeCLM775 (Lprime)
open MWLitL8CshellLeanTwin1192 (L8PropShell1192)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OriginalL8Inverse

theorem solve (C : ℝ) (hL8 : L8PropShell1192 C) (f : Fprime) :
    ∃ u : Xprime, Lprime u=f ∧ ‖u‖≤8*C*‖f‖ := by
  obtain ⟨a,ha,ht⟩ := Input3PositiveApprox.original_approximation f
  choose u hu using fun n => (Input3FiniteForcing.finite_solve_bound C hL8 (a n) (ha n).1).exists
  apply Input3FiniteForcing.bounded_closure u f
  · intro n
    exact (hu n).2.2.trans ((mul_le_mul_of_nonneg_left (ha n).2 hL8.1).trans_eq (by ring))
  · intro p hp
    simpa only [fun n => (hu n).1] using ht p hp

theorem inverse_eight (C : ℝ) (hL8 : L8PropShell1192 C) :
    ∃ R : Fprime →L[ℝ] Xprime, (∀ f, ‖R f‖ ≤ 8*C*‖f‖) ∧
      R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
      Lprime.comp R = ContinuousLinearMap.id ℝ Fprime :=
  Input3FiniteForcing.inverse_of_exists (8*C) (solve C hL8)

theorem original_inverse (C : ℝ) (hL8 : L8PropShell1192 C) :
    ∃ R : Fprime →L[ℝ] Xprime, (∀ f, ‖R f‖ ≤ 16*C*‖f‖) ∧
      R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
      Lprime.comp R = ContinuousLinearMap.id ℝ Fprime :=
  Input3FiniteForcing.inverse_of_approximation Input3PositiveApprox.bounded_finite_approximation C hL8

theorem fredholm_zero (C : ℝ) (hL8 : L8PropShell1192 C) :
    KWFred371.IsFredholmAtPin Lprime ∧ KWFred371.fredIndex Lprime=0 := by
  have hker : LinearMap.ker Lprime=⊥ := LinearMap.ker_eq_bot.mpr Input3PhysicalInjective.injective
  have hsurj : Function.Surjective Lprime := fun f => (solve C hL8 f).imp (fun _ h => h.1)
  have hran : LinearMap.range Lprime=⊤ := LinearMap.range_eq_top.mpr hsurj
  haveI : Subsingleton (Fprime ⧸ (⊤ : Submodule ℝ Fprime)) := Submodule.subsingleton_quotient_iff_eq_top.mpr rfl
  constructor
  · constructor
    · rw [hker]; infer_instance
    · rw [hran]; exact isClosed_univ
    · rw [hran]; exact Module.Finite.of_finite
  · unfold KWFred371.fredIndex
    rw [hker,hran,finrank_bot,Module.finrank_zero_of_subsingleton]
    simp

end Input3OriginalL8Inverse
