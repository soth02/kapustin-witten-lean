import KerRealPompeiuDisk789

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntOffCone223
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation

theorem pair_norm_sq (v : PairValue) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) v)

theorem radius_sq (a : ℝ) (z : SpatialPoint) :
    strandRadius a z ^ 2 = (z 0-a)^2+(z 1)^2+(z 2)^2 := by
  exact Real.sq_sqrt (by positivity)

theorem product_identity (d : Data) (z : SpatialPoint) :
    (polyP d z)^2 + (polyQ z)^2 =
      ((z 0-d.a)^2+(z 1)^2)*((z 0+d.a)^2+(z 1)^2) := by
  unfold polyP polyQ
  ring

theorem quotient_norm_sq (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint)
    (hR : (polyP d z)^2+(polyQ z)^2 ≠ 0) :
    ‖muQuotient d b z‖^2 = ‖b z‖^2 / (2*((polyP d z)^2+(polyQ z)^2)) := by
  rw [pair_norm_sq, pair_norm_sq]
  simp only [muQuotient, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_pow]
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [mul_pow, hs]
  ring

theorem kci_off_cone223 (d : Data) (M lam : ℝ) (hlam : 0 < lam)
    (weight : SpatialPoint → ℝ) (hW : WeightBound d.a M weight)
    (b : SpatialPoint → PairValue) (z : SpatialPoint) (hz : z ∈ spatialH)
    (hp : lam ^ 2 * (z 2) ^ 2 ≤ (z 0 - d.a) ^ 2 + (z 1) ^ 2)
    (hm : lam ^ 2 * (z 2) ^ 2 ≤ (z 0 + d.a) ^ 2 + (z 1) ^ 2) :
    ‖weight z • muQuotient d b z‖ ^ 2 / (z 2) ^ 4 ≤
      Real.exp (2 * M) * (1 + (lam ^ 2)⁻¹) ^ 2 / 2 * ‖heightDivide 1 b z‖ ^ 2 := by
  have hy : 0 < z 2 := hz
  let A := (z 0-d.a)^2+(z 1)^2
  let B := (z 0+d.a)^2+(z 1)^2
  let C := 1+(lam^2)⁻¹
  have hl : 0 < lam^2 := sq_pos_of_pos hlam
  have hA : 0 < A := lt_of_lt_of_le (mul_pos hl (sq_pos_of_pos hy)) hp
  have hB : 0 < B := lt_of_lt_of_le (mul_pos hl (sq_pos_of_pos hy)) hm
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hya : (z 2)^2 ≤ A*(lam^2)⁻¹ := by
    apply (le_div_iff₀ hl).2
    simpa [mul_comm] using hp
  have hyb : (z 2)^2 ≤ B*(lam^2)⁻¹ := by
    apply (le_div_iff₀ hl).2
    simpa [mul_comm] using hm
  have hra : strandRadius d.a z ^ 2 ≤ A*C := by rw [radius_sq]; dsimp [A, C] at *; nlinarith
  have hrb : strandRadius (-d.a) z ^ 2 ≤ B*C := by
    rw [radius_sq]; simp only [sub_neg_eq_add]; dsimp [B, C] at *; nlinarith
  have hr : strandRadius d.a z ^ 2 * strandRadius (-d.a) z ^ 2 ≤ A*B*C^2 := by
    calc
      _ ≤ (A*C)*(B*C) := mul_le_mul hra hrb (sq_nonneg _) (mul_nonneg hA.le hC)
      _ = _ := by ring
  have hw0 : 0 ≤ weight z := le_trans (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hy.le)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (hW.2.2 z hz).1
  have hr0 : 0 ≤ strandRadius d.a z := Real.sqrt_nonneg _
  have hr1 : 0 ≤ strandRadius (-d.a) z := Real.sqrt_nonneg _
  have hw : (weight z)^2 ≤ Real.exp (2*M)*(z 2)^2*(A*B*C^2) := by
    have h := (sq_le_sq₀ hw0 (by positivity)).2 (hW.2.2 z hz).2
    have he : (Real.exp M)^2 = Real.exp (2*M) := by
      rw [two_mul, Real.exp_add, pow_two]
    simp only [mul_pow] at h
    rw [he] at h
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.exp_pos (2*M)).le (sq_nonneg (z 2)))
      nlinarith only [hh])
  have hR : (polyP d z)^2+(polyQ z)^2 = A*B := product_identity d z
  have hn := quotient_norm_sq d b z (by rw [hR]; positivity)
  have hd : ‖heightDivide 1 b z‖^2 = ‖b z‖^2/(z 2)^2 := by
    simp only [heightDivide, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, pow_one]
    ring
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn, hR, hd]
  change (weight z)^2 * (‖b z‖^2 / (2*(A*B))) / (z 2)^4 ≤
    Real.exp (2*M)*C^2/2*(‖b z‖^2/(z 2)^2)
  have hmain := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ ‖b z‖^2 / (2*(A*B)*(z 2)^4) by positivity)
  convert hmain using 1 <;> field_simp <;> ring

end KerRealKCIntOffCone223
