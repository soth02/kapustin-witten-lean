import Input3RemoteFloorReduction
import A3HolderWeight
open Set KWTargetPerturbation KWA3HolderSpace KWA3HolderWeight
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A field with linear height growth and a Lipschitz estimate on nearby pairs of the
patch has every required weight up to and including one. The patch need not be convex. -/
theorem holder_of_growth {Ω : Set Point} (hΩ : HeightPatch Ω) {f : Point→E}
    {B L d μ γ : ℝ} (hB : 0≤B) (hL : 0≤L) (hd : 0<d)
    (hv : ∀ p∈Ω, ‖f p‖≤B*p 3)
    (hl : ∀ p∈Ω, ∀ q∈Ω, dist p q<d → dist p q≤p 3/2 → ‖f p-f q‖≤L*dist p q)
    (hμ : μ≤1) (hγ : 0<γ) (hγ1 : γ≤1) : WeightedHolderOn Ω μ γ f := by
  apply weightedHolder_lower_weight hΩ hμ hγ hγ1
  let A := max L (2*B/d)
  have hA : 0≤A := hL.trans (le_max_left ..)
  have he (p : Point) : normalizedField 1 f p=(p 3)⁻¹ • f p := by simp only [normalizedField,Real.rpow_neg_one]
  refine ⟨A+B,add_nonneg hA hB,?_,?_⟩
  · intro p hp
    have hy := (hΩ p hp).1
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),←div_eq_inv_mul]
    exact ((div_le_iff₀ hy).mpr (hv p hp)).trans (le_add_of_nonneg_left hA)
  · intro p hp q hq H
    have hp0 := (hΩ p hp).1
    have hq0 := (hΩ q hq).1
    have hraw : ‖f p-f q‖≤A*dist p q := by
      by_cases h : dist p q<d
      · exact (hl p hp q hq h H).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
      · have t : 2*B≤(2*B/d)*dist p q := by
          calc
            2*B = (2*B/d)*d := (div_mul_cancel₀ _ hd.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
        apply (norm_sub_le _ _).trans
        apply (add_le_add (hv p hp) (hv q hq)).trans
        have hsum := add_le_add (mul_le_of_le_one_right hB (hΩ p hp).2)
          (mul_le_of_le_one_right hB (hΩ q hq).2)
        exact hsum.trans ((by linarith : B+B≤(2*B/d)*dist p q).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))
    have hcoord : |q 3-p 3|≤dist p q := by
      rw [abs_sub_comm]
      simpa only [dist_eq_norm,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (p-q) (3:Fin 4)
    have eq : (p 3)⁻¹ • f p - (q 3)⁻¹ • f q =
        (p 3)⁻¹ • (f p-f q)+((p 3)⁻¹-(q 3)⁻¹) • f q := by rw [smul_sub,sub_smul];abel
    have hi : |(p 3)⁻¹-(q 3)⁻¹|=|q 3-p 3|/(p 3*q 3) := by
      rw [←abs_of_pos (mul_pos hp0 hq0),←abs_div]
      congr 1
      field_simp
    have hdif : ‖normalizedField 1 f p-normalizedField 1 f q‖≤(A+B)*(dist p q/p 3) := by
      rw [he,he,eq]
      apply (norm_add_le _ _).trans
      simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp0),hi]
      have ts := mul_le_mul (div_le_div_of_nonneg_right hcoord (mul_nonneg hp0.le hq0.le))
        (hv q hq) (norm_nonneg _) (div_nonneg dist_nonneg (mul_nonneg hp0.le hq0.le))
      exact (add_le_add (mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hp0.le)) ts).trans_eq (by field_simp;ring)
    have h0 : 0≤dist p q/p 3 := div_nonneg dist_nonneg hp0.le
    have h1 : dist p q/p 3≤1 := (div_le_one hp0).mpr (by linarith)
    apply hdif.trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg hA hB)
    rcases h0.eq_or_lt with h|h
    · simp [←h,Real.zero_rpow hγ.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h h1 hγ1

end Input3LocalGreen
