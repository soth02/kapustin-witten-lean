import Defs437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open KWDataExist212 KWMinimumTarget KWTargetApproximation

theorem prodR_pos (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) : 0 < prodR p := by
  unfold prodR
  apply mul_pos <;> apply Real.sqrt_pos.2 <;> nlinarith [sq_nonneg (p.1-4), sq_nonneg (p.1-(-4)), sq_nonneg p.2.1, sq_pos_of_pos hy]

theorem height_le_radius (c : ℝ) (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) :
    p.2.2 ≤ Real.sqrt ((p.1-c)^2+p.2.1^2+p.2.2^2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (p.1-c), sq_nonneg p.2.1]

theorem height_sq_le_prodR (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) : p.2.2^2 ≤ prodR p := by
  simpa [pow_two, prodR] using mul_le_mul (height_le_radius 4 p hy) (height_le_radius (-4) p hy) hy.le (Real.sqrt_nonneg _)

theorem upper_gap (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) :
    upper p - scal p = Real.log (1+p.2.2^2/(3*prodR p)) := by
  have hp := prodR_pos p hy
  have he : p.2.2 * (prodR p + p.2.2^2/3) = (p.2.2*prodR p)*(1+p.2.2^2/(3*prodR p)) := by
    field_simp
    <;> ring
  change Real.log (p.2.2*(prodR p+p.2.2^2/3)) - Real.log (p.2.2*prodR p) = _
  rw [he, Real.log_mul (mul_pos hy hp).ne' (by positivity : (1+p.2.2^2/(3*prodR p)) ≠ 0)]
  ring

theorem upper_bounds (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) :
    scal p ≤ upper p ∧ upper p ≤ scal p + Real.log (4/3) := by
  have hp := prodR_pos p hy
  have hgap := upper_gap p hy
  have hlo : 1 ≤ 1+p.2.2^2/(3*prodR p) := le_add_of_nonneg_right (by positivity)
  have hhi : 1+p.2.2^2/(3*prodR p) ≤ (4:ℝ)/3 := by
    have := height_sq_le_prodR p hy
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).2
    have hd : p.2.2^2/(3*prodR p) ≤ 1/3 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by nlinarith)
    linarith
  have hloglo := Real.log_nonneg hlo
  have hloghi := Real.log_le_log (by positivity : 0 < 1+p.2.2^2/(3*prodR p)) hhi
  constructor <;> linarith

theorem distanceProduct_eq (u : KWCoordinateLaplacian.Point → ℝ) (p : KWTargetPerturbation.Point) :
    distanceProduct (withScalar u) p = distanceProduct dstar p := rfl

theorem S2_of_sandwich (u : KWCoordinateLaplacian.Point → ℝ)
    (hs : ∀ p, 0 < p.2.2 → scal p ≤ u p ∧ u p ≤ upper p) : S2 (withScalar u) := by
  refine ⟨Real.log (4/3), Real.log_nonneg (by norm_num), ?_⟩
  intro p hp
  rw [distanceProduct_eq, ← dstar_U]
  change |u (p 1,p 2,p 3)-scal (p 1,p 2,p 3)| ≤ _
  have h := hs (p 1,p 2,p 3) hp
  have hb := upper_bounds (p 1,p 2,p 3) hp
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith
end KWBarrier437
