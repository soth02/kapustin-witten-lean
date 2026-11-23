import Input3CutHeightNorms
open KWTargetPerturbation KWMW268 KWFprime255 KWFprime257 KWFprimeLimit261
set_option autoImplicit false
noncomputable section
namespace Input3WeightedNear

/-- The indicial interval gives a weight difference of order one in the height gap,
uniformly even for negative exponents. -/
theorem rpow_difference {t μ : ℝ} (ht : 1/6 ≤ t) (hm : -1≤μ) (hm' : μ≤1) :
    |t^μ-1| ≤ 6*|t-1| := by
  have h0 : 0<t := by linarith
  have hi : t⁻¹ ≤ 6 := by rw [←one_div]; exact (div_le_iff₀ h0).mpr (by linarith)
  have he : t⁻¹-1 = -(t-1)*t⁻¹ := by field_simp
  have ha : |t⁻¹-1| ≤ 6*|t-1| := by
    rw [he,abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr h0.le),mul_comm]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have hz : |t-1| ≤ 6*|t-1| := by linarith [abs_nonneg (t-1)]
  rw [abs_le] at ha hz ⊢
  by_cases h : 1≤t
  · have lo := Real.rpow_le_rpow_of_exponent_le h hm
    have up := Real.rpow_le_rpow_of_exponent_le h hm'
    rw [Real.rpow_neg_one] at lo; rw [Real.rpow_one] at up
    constructor <;> linarith [ha.1,hz.2]
  · have lo := Real.rpow_le_rpow_of_exponent_ge h0 (lt_of_not_ge h).le hm'
    have up := Real.rpow_le_rpow_of_exponent_ge h0 (lt_of_not_ge h).le hm
    rw [Real.rpow_one] at lo; rw [Real.rpow_neg_one] at up
    constructor <;> linarith [hz.1,ha.2]

theorem defining_lipschitz : ∃ L : ℝ, 0<L ∧ ∀ y s : ℝ, 0<y → y<4 → 0<s → s<4 →
    |rS s-rS y| ≤ L*|s-y| := by
  obtain ⟨L,hL,hLip⟩ := psi_lip
  refine ⟨1+4*L,by positivity,?_⟩
  intro y s hy hy4 hs hs4
  have he (v : ℝ) (hv : 0<v) : rS v = psi v*v := by rw [←rS_div_eq_psi hv]; field_simp
  rw [he s hs,he y hy]
  rw [show psi s*s-psi y*y = psi s*(s-y)+(psi s-psi y)*y by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (psi_pos_le hs hs4).1,abs_of_pos hy]
  have H := mul_le_mul (hLip s ⟨hs.le,hs4.le⟩ y ⟨hy.le,hy4.le⟩) hy4.le hy.le (mul_nonneg hL (abs_nonneg _))
  nlinarith only [H,mul_le_mul_of_nonneg_right (psi_pos_le hs hs4).2 (abs_nonneg (s-y))]

theorem defining_weight_difference : ∃ C : ℝ, 0<C ∧ ∀ μ y s : ℝ, -1≤μ → μ≤1 →
    0<y → y≤3 → 0<s → s≤3 → y/2≤s →
    |(rS s/rS y)^μ-1| ≤ C*(|s-y|/y) := by
  obtain ⟨L,hL,H⟩ := defining_lipschitz
  refine ⟨18*L,by positivity,?_⟩
  intro μ y s hm hm' hy hy3 hs hs3 hhalf
  have hsy := rS_pos hy (by linarith)
  have hsry := Input3NormTransport.lid_compare hy hy3
  have hsrs := Input3NormTransport.lid_compare hs hs3
  have hrat : 1/6 ≤ rS s/rS y := (le_div_iff₀ hsy).mpr (by linarith [rS_le_self hy.le])
  apply (rpow_difference hrat hm hm').trans
  rw [show rS s/rS y-1 = (rS s-rS y)/rS y by field_simp,abs_div,abs_of_pos hsy]
  have hratio : |rS s-rS y|/rS y ≤ 3*L*(|s-y|/y) := by
    rw [show 3*L*(|s-y|/y)=3*(L*|s-y|)/y by ring]
    apply (div_le_div_iff₀ hsy hy).mpr
    apply (mul_le_mul_of_nonneg_right (H y s hy (by linarith) hs (by linarith)) hy.le).trans
    nlinarith only [mul_le_mul_of_nonneg_left hsry (mul_nonneg hL.le (abs_nonneg (s-y)))]
  linarith only [hratio]

end Input3WeightedNear
