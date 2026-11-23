import Consumer330

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace Input2PotentialFiniteRowControls449
open KWSzaHtail258 KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticSlices KWA3TransverseSymmetry KWPairPrincipal314

/-- The original Controls330 datum, with no ValidData premise. -/
noncomputable def datum : KWTargetApproximation.Data where
  a := 1
  profile := fun _ _ => 0
  planarCutoff := fun _ _ => 0
  r1 := 1/8
  r2 := 1/4
  Y := 1
  interpolation := fun _ => 0
  heightCutoff := fun _ => 0
  scalar := fun _ => 0

noncomputable def point (height : ℝ) : SpatialPoint := ![2,0,height]
noncomputable def seed : CValue := EuclideanSpace.single (5,2) (2 + 3 * Complex.I)
noncomputable def probe : CValue := EuclideanSpace.single (0,0) (5 + 7 * Complex.I)

/-- Normalized output slot zero is exactly the original gauge row. -/
theorem normalized_gauge_row (a : Fin 8 → Vec) :
    reconstructedPotential 0 1 3 0 a 0 0 =
      gaugeS (staticA 0) (staticPhi 1 3 0 0)
        (connectionValue a) (higgsValue a) 0 0 := rfl

/-- A single real coordinate, before any seed or complex expansion. -/
theorem real_row_lookup (a : Fin 8 → Vec) :
    reconstructedPotential 0 1 3 0 a 0 0 = 3 * a 5 2 - 3 * a 6 1 := by
  rw [normalized_gauge_row]
  simp [gaugeS, cov, bracket, staticA, staticPhi, connectionValue, higgsValue]
  ring

theorem seed_re_active : reSlots seed 5 2 = 2 := by
  norm_num [reSlots, seed, EuclideanSpace.single_apply]
theorem seed_re_inactive : reSlots seed 6 1 = 0 := by
  norm_num [reSlots, seed, EuclideanSpace.single_apply,
    show (6 : Fin 8) ≠ 5 by decide]
theorem seed_im_active : imSlots seed 5 2 = 3 := by
  norm_num [imSlots, seed, EuclideanSpace.single_apply]
theorem seed_im_inactive : imSlots seed 6 1 = 0 := by
  norm_num [imSlots, seed, EuclideanSpace.single_apply,
    show (6 : Fin 8) ≠ 5 by decide]

theorem real_seed_row : reconstructedPotential 0 1 3 0 (reSlots seed) 0 0 = 6 := by
  rw [real_row_lookup, seed_re_active, seed_re_inactive]
  norm_num
theorem imag_seed_row : reconstructedPotential 0 1 3 0 (imSlots seed) 0 0 = 9 := by
  rw [real_row_lookup, seed_im_active, seed_im_inactive]
  norm_num

theorem point_positive : 0 < point 3 2 := by
  change (0 : ℝ) < 3
  norm_num
theorem point_boundary : point 0 2 = 0 := rfl
theorem boundary_not_positive : ¬ (0 < point 0 2) := by
  rw [point_boundary]
  exact lt_irrefl 0
theorem seed_nonzero : seed ≠ 0 := by
  intro h
  have hc := congrArg (fun u : CValue => (u (5,2)).re) h
  norm_num [seed, EuclideanSpace.single_apply] at hc
theorem probe_nonzero : probe ≠ 0 := by
  intro h
  have hc := congrArg (fun u : CValue => (u (0,0)).re) h
  norm_num [probe, EuclideanSpace.single_apply] at hc

theorem gradient_zero (x : SpatialPoint) (j : Fin 3) :
    KWStaticKWReconstruction.gradient (KWTargetApproximation.U datum) j
      (insertTime 0 x) = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) ((insertTime 0 x) j.succ) = 0
  simp

theorem polynomial_real (height : ℝ) :
    KWTargetApproximation.Pr datum (insertTime 0 (point height)) = 3 := by
  change (KWComplexRootPotential.polynomial [(1,0),(-1,0)] 2 0).re = 3
  norm_num [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
    Complex.mul_re, Complex.mul_im]

theorem polynomial_imag (height : ℝ) :
    KWTargetApproximation.Pi datum (insertTime 0 (point height)) = 0 := by
  change (KWComplexRootPotential.polynomial [(1,0),(-1,0)] 2 0).im = 0
  norm_num [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
    Complex.mul_re, Complex.mul_im]

theorem point_nonroot :
    KWComplexRootPotential.polynomial (KWTargetApproximation.roots datum) 2 0 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
    KWTargetApproximation.roots, datum, Complex.mul_re, Complex.mul_im] at hr

/-- A known non-member of the nonroot condition, at either boundary height. -/
theorem root_member :
    KWComplexRootPotential.polynomial (KWTargetApproximation.roots datum) 1 0 = 0 := by
  norm_num [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
    KWTargetApproximation.roots, datum, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem real_fixture (height : ℝ) (a : Fin 8 → Vec) :
    KWA3TransverseSymmetry.potential datum (point height) a =
      reconstructedPotential 0 1 3 0 a := by
  rw [actual_potential_formula]
  simp only [gradient_zero, polynomial_real, polynomial_imag]
  change reconstructedPotential (0 : Vec) (Real.exp (-(0 : ℝ))) 3 0 a = _
  norm_num

theorem fixture_row (height : ℝ) :
    KWPairConsumer330.potential datum (point height) seed (0,0) = 6 + 9 * Complex.I := by
  rw [KWPairConsumer330.potential_eq]
  unfold KWPairPotential330.potential
  rw [real_fixture, real_fixture]
  change (reconstructedPotential 0 1 3 0 (reSlots seed) 0 0 : ℂ) +
    Complex.I * (reconstructedPotential 0 1 3 0 (imSlots seed) 0 0 : ℂ) = _
  rw [real_seed_row, imag_seed_row]
  norm_num
  ring

theorem fixture_left (height : ℝ) :
    ⟪KWPairConsumer330.potential datum (point height) seed, probe⟫_ℂ =
      93 - 3 * Complex.I := by
  rw [probe, EuclideanSpace.inner_single_right, fixture_row]
  norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem fixture_right (height : ℝ) :
    ⟪seed, KWPairConsumer330.potential datum (point height) probe⟫_ℂ =
      93 - 3 * Complex.I := by
  rw [← KWPairConsumer330.potential_clause, fixture_left]

theorem positive_member :
    ⟪KWPairConsumer330.potential datum (point 3) seed, probe⟫_ℂ =
      ⟪seed, KWPairConsumer330.potential datum (point 3) probe⟫_ℂ :=
  KWPairConsumer330.potential_clause datum (point 3) seed probe

theorem boundary_member :
    ⟪KWPairConsumer330.potential datum (point 0) seed, probe⟫_ℂ =
      ⟪seed, KWPairConsumer330.potential datum (point 0) probe⟫_ℂ :=
  KWPairConsumer330.potential_clause datum (point 0) seed probe

theorem wrong_minus_sign_refuted :
    ¬ (∀ (d : KWTargetApproximation.Data) (x : SpatialPoint) (z w : CValue),
      ⟪KWPairConsumer330.potential d x z, w⟫_ℂ =
        -⟪z, KWPairConsumer330.potential d x w⟫_ℂ) := by
  intro h
  have hf := h datum (point 3) seed probe
  rw [fixture_left, fixture_right] at hf
  have hr := congrArg Complex.re hf
  norm_num at hr

theorem boundary_wrong_minus_sign :
    ⟪KWPairConsumer330.potential datum (point 0) seed, probe⟫_ℂ ≠
      -⟪seed, KWPairConsumer330.potential datum (point 0) probe⟫_ℂ := by
  rw [fixture_left, fixture_right]
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

/-- A scalar comparison only; this does not refute consistent bilinear symmetry. -/
theorem unconjugated_prediction :
    (6 + 9 * Complex.I) * (5 + 7 * Complex.I) = -33 + 87 * Complex.I := by
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem wrong_conjugation_refuted :
    ⟪KWPairConsumer330.potential datum (point 3) seed, probe⟫_ℂ ≠
      -33 + 87 * Complex.I := by
  rw [fixture_left]
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

theorem boundary_wrong_conjugation :
    ⟪KWPairConsumer330.potential datum (point 0) seed, probe⟫_ℂ ≠
      -33 + 87 * Complex.I := by
  rw [fixture_left]
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

end Input2PotentialFiniteRowControls449
