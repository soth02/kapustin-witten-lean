import ScalarBoxFromBalls
import ScalarBoxStrongEquation

noncomputable section
open Set Filter MeasureTheory KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWBarrier437 KWEJoin467 KWRLap453
open scoped Topology ContDiff
namespace KWScalarBox

/-- Qualitative linear interior regularity. A continuous distributional solution of Δu = g
with C^k right side gains one derivative on the open half-space. -/
def PoissonGain : Prop :=
  ∀ (k : ℕ) (u g : Point → ℝ), ContinuousOn u scalarHalfSpace →
    ContDiffOn ℝ k g scalarHalfSpace →
    (∀ φ : Point → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ scalarHalfSpace →
      (∫ p, u p * classicalLap φ p - g p * φ p) = 0) →
    ContDiffOn ℝ (k+1 : ℕ) u scalarHalfSpace

theorem smooth_of_linear_gain (gain : PoissonGain) {u : Point → ℝ}
    (hu : ContinuousOn u scalarHalfSpace) (hw : WeakEquation u) :
    ContDiffOn ℝ ∞ u scalarHalfSpace := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    let g := fun p : Point => -(coefficient p * Real.exp (-2*u p))
    apply gain k u g hu
    · have hcoef := coefficient_smooth.of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
      exact (hcoef.mul (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul ih))).neg
    · intro φ hφ hs hH
      simpa only [g,sub_neg_eq_add,neg_mul,weakIntegrand] using hw φ hφ hs hH

/-- A single smooth trapped scalar with the program's original S1, S2 and S3 clauses. -/
theorem background (dirichlet : KWE1Bdd300.E1BddSmooth) (gain : PoissonGain) :
    ∃ u : Point → ℝ, ScalarData (withScalar u) ∧
      (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ upper p) ∧
      ∀ v : Point → ℝ, TrappedOn scalarHalfSpace v → EqOn u v scalarHalfSpace := by
  obtain ⟨u,hu,hw,htrap,h2,h3⟩ := weak_background_of_bounded_dirichlet dirichlet
  have hm := smooth_of_linear_gain gain hu hw
  have hc := hm.of_le two_le_infty
  have he := classical_of_weak hc hw
  have hs1 : S1 (withScalar u) := by
    intro p hp
    exact (residual_eq_slice u hc p hp).symm.trans (he p hp)
  have ht : TrappedOn scalarHalfSpace u :=
    ⟨hu,hc.mono interior_subset,fun p hp => he p (interior_subset hp),htrap⟩
  exact ⟨u,⟨hm,hs1,h2,h3⟩,htrap,fun _ hv => eq_on_half ht hv⟩

end KWScalarBox
