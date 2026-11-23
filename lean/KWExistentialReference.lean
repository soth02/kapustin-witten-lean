import KWPositiveWeakTest
import KWPoissonInteriorGain

noncomputable section
open Set KWPoisson KWBoxLinear KWCoordinateLaplacian KWMinimumTarget KWDataExist212
open KWEJoin467 KWRLap453 KWScalarBox
open scoped ContDiff
namespace KWExistentialSource

/-- The continuous Dirichlet operators solve the classical equation by the signed local test. -/
theorem box_solvers : PoissonBoxes := by
  intro n
  obtain ⟨P⟩ := weak_dirichlet n
  have reg (k : ℕ) (f : Field n) (hf : Reg k f) : Reg (k+1) (P.solve f) :=
    KWInteriorRegularity.local_gain _ isOpen_interior (interior_subset.trans (in_half n)) k _ _
      ((lift_cont _).mono interior_subset) hf.neg (P.equation f)
  refine ⟨⟨P.solve,P.stable,fun f => reg 0 f (contDiffOn_zero.mpr ((lift_cont _).mono interior_subset)),?_,P.zero_boundary⟩⟩
  intro f hf
  have hc := reg 1 f hf
  refine ⟨hc,fun p hp => ?_⟩
  have he := local_strong isOpen_interior hc ((lift_cont f).mono interior_subset).neg (P.equation f) hp
  linarith

/-- One reference-geometry scalar satisfies the original S clauses and the pointwise barriers. -/
theorem reference : ∃ u : Point → ℝ, ScalarData (withScalar u) ∧
    (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ KWBarrier437.upper p) := by
  obtain ⟨u,hc,hw,hr,h2,h3⟩ := weak_from_poisson box_solvers
  have hs := smooth_of_linear_gain KWInteriorRegularity.half_space_gain hc hw
  have hclass := hs.of_le two_le_infty
  let g := fun p => -(coefficient p * Real.exp (-2*u p))
  have hg : ContinuousOn g scalarHalfSpace := (coefficient_smooth.continuousOn.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hc))).neg
  have hgw : WeakOn scalarHalfSpace u g := by
    intro φ hφ hc' hs'
    simpa only [g,sub_neg_eq_add,neg_mul,weakIntegrand] using hw φ hφ hc' hs'
  have he := local_strong isOpen_scalarHalfSpace hclass hg hgw
  refine ⟨u,⟨hs,fun p hp => (residual_eq_slice u hclass p hp).symm.trans ?_,h2,h3⟩,hr⟩
  exact add_eq_zero_iff_eq_neg.mpr (he hp)

end KWExistentialSource
