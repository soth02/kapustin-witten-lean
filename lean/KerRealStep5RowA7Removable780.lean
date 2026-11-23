import AnalyticShapes713

/-! Partial algebraic infrastructure for A7.Removable. No removability theorem is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA7Removable780
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open scoped ContDiff

/-- The real norm-square factorization, valid also at y = 0 and below. -/
theorem divisor_factorization (d : Data) (z : SpatialPoint) :
    (polyP d z)^2 + (polyQ z)^2 =
      ((z 0-d.a)^2+(z 1)^2) * ((z 0+d.a)^2+(z 1)^2) := by
  unfold polyP polyQ
  ring

/-- Exact divisor geometry. No height restriction is needed. -/
theorem divisor_iff (d : Data) (ha : 0 < d.a) (z : SpatialPoint) :
    (polyP d z)^2 + (polyQ z)^2 = 0 ↔
      z 1 = 0 ∧ (z 0 = d.a ∨ z 0 = -d.a) := by
  constructor
  · intro h
    have hp : polyP d z = 0 := by nlinarith [sq_nonneg (polyQ z)]
    have hq : polyQ z = 0 := by nlinarith [sq_nonneg (polyP d z)]
    have hxy : z 0 * z 1 = 0 := by unfold polyQ at hq; nlinarith
    have hy : z 1 = 0 := by
      rcases mul_eq_zero.mp hxy with hx | hy
      · unfold polyP at hp
        rw [hx] at hp
        nlinarith [sq_nonneg (z 1), sq_pos_of_pos ha]
      · exact hy
    refine ⟨hy, ?_⟩
    have hx : (z 0-d.a)*(z 0+d.a) = 0 := by
      unfold polyP at hp
      rw [hy] at hp
      nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left; linarith
    · right; linarith
  · rintro ⟨hy, hx | hx⟩ <;> simp [polyP, polyQ, hy, hx]

/-- The numerator's squared length has precisely the expected divisor factor. -/
theorem numerator_energy (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint) :
    (polyP d z*b z 0-polyQ z*b z 1)^2 +
      (polyP d z*b z 1+polyQ z*b z 0)^2 =
    ((polyP d z)^2+(polyQ z)^2) * ((b z 0)^2+(b z 1)^2) := by
  ring

/-- The quotient reconstructs b away from the divisor, including its sqrt(2) normalization. -/
theorem quotient_reconstruct (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint)
    (h : (polyP d z)^2+(polyQ z)^2 ≠ 0) :
    Real.sqrt 2 • conjugateProduct d (muQuotient d b z) z = b z := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [conjugateProduct, muQuotient]
  all_goals field_simp [hs, h] <;> ring

/-- Totalization sets the quotient to zero on the divisor; that is not the smooth fill-in. -/
theorem quotient_on_divisor (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint)
    (h : (polyP d z)^2+(polyQ z)^2 = 0) : muQuotient d b z = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [muQuotient, h]

/-- Zero data have zero quotient everywhere, including both strand lines. -/
theorem quotient_zero (d : Data) : muQuotient d (fun _ => 0) = (fun _ => 0) := by
  funext z
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [muQuotient]

/-- MuRelations at zero holds for every weight, without hidden positivity guards. -/
theorem zero_relations (weight : SpatialPoint → ℝ) (z : SpatialPoint) :
    MuRelations weight (fun _ => 0) (fun _ => 0) (fun _ => 0) z := by
  constructor
  · apply PiLp.ext
    intro i
    simp [pairDerivative, spatialCoordDeriv]
  · simp [pairDerivative, spatialCoordDeriv]

/-- A genuine extension fixture at the original conclusion, independent of Removable. -/
theorem zero_extension (d : Data) (weight : SpatialPoint → ℝ) :
    ∃ m : SpatialPoint → PairValue, PairSmooth m ∧
      (∀ z ∈ spatialH, (polyP d z)^2+(polyQ z)^2 ≠ 0 →
        m z = muQuotient d (fun _ => 0) z) ∧
      ∀ z ∈ spatialH, MuRelations weight (fun _ => 0) (fun _ => 0) m z := by
  refine ⟨fun _ => 0, contDiffOn_const, ?_, ?_⟩
  · intro z hz hd
    rw [quotient_zero]
  · intro z hz
    exact zero_relations weight z

end KerRealStep5RowA7Removable780
