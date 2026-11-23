import Input2KnotChargedTests
import Input2KnotMultiplierFamily
import Input2KnotTestWeight
open MeasureTheory Set KWSzaHtail258 KWSeamm280 KWTargetApproximation KWMinimumTarget
open Input2PolarTensorCore946 Input2KnotRecovery Input2ActualRadialClifford268
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

theorem sphere_gamma_norm (n : Sphere3) (v : CValue) : ‖radialGamma (n:Euc3) v‖=‖v‖ := by
  have h : (∑ i:Fin 3,((n:Euc3) i)^2)=1 := by
    simpa only [Fin.sum_univ_three] using Input2PolarTensorDerivative957.sphere3_sum_sq n
  have hh := radialGamma_norm_sq (n:Euc3) v
  rw [h,one_mul] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem action_bound (d : Data) (k : Fin 2) {ρ ε : ℝ} (_hε : 0≤ε)
    (hA : ∀ R∈Ioo 0 ρ,∀ n : Sphere3, 0<(n:Euc3) 2→ (n:Euc3) 2*‖remainderOp d k R n‖≤ε)
    {f : Euc3→CValue} (hf : ContDiff ℝ ∞ f) (φ : ℝ→ℂ)
    (p : ℝ×Sphere3) (hn : 0<(p.2:Euc3) 2) :
    ‖actionProfile d (KWTargetApproximation.center d k) ρ (flatTest k f) φ p‖^2 ≤
    3*(‖deriv φ p.1‖^2*‖f (p.2:Euc3)‖^2+
      ‖φ p.1/(p.1:ℂ)‖^2*‖modelAction f p.2‖^2+
      ‖φ p.1/(p.1:ℂ)‖^2*(ε^2*‖((p.2:Euc3) 2)⁻¹ • f (p.2:Euc3)‖^2)) := by
  rcases p with ⟨R,n⟩
  by_cases hR : R∈Ioo 0 ρ
  · rw [true_core_action d k hR n hf φ]
    let v := f (n:Euc3)
    let b := modelAction f n
    let α := φ R/(R:ℂ)
    let W := ‖((n:Euc3) 2)⁻¹ • v‖
    have hM : ‖remainderOp d k R n‖≤ε*((n:Euc3) 2)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ hn]; simpa only [mul_comm] using hA R hR n hn
    have h1 : ‖remainderOp d k R n (colour k v)‖≤ε*W := by
      refine ((remainderOp d k R n).le_opNorm _).trans ?_
      simpa only [W,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),LinearIsometryEquiv.norm_map,mul_assoc]
        using mul_le_mul_of_nonneg_right hM (norm_nonneg (colour k v))
    have h2 : ‖radialGamma (n:Euc3) (deriv φ R • colour k v + α • colour k b)+α • remainderOp d k R n (colour k v)‖ ≤
        ‖deriv φ R‖*‖v‖ + ‖α‖*‖b‖ + ‖α‖*(ε*W) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [sphere_gamma_norm]
        simpa only [norm_smul,LinearIsometryEquiv.norm_map] using norm_add_le (deriv φ R • colour k v) (α • colour k b)
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg α)
    have h3 (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (by
      simpa only [mul_pow] using h3 (‖deriv φ R‖*‖v‖) (‖α‖*‖b‖) (‖α‖*(ε*W)))
  · have ez : actionProfile d (KWTargetApproximation.center d k) ρ (flatTest k f) φ (R,n)=0 := if_neg hR
    rw [ez,norm_zero,zero_pow (by decide : 2≠0)]
    positivity

end Input2AngularGraph
