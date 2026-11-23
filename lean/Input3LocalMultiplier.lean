import Input3HorizontalCutoff
import Input3PeriodEnergy
import Input3PeriodSlotBounds
open scoped ContDiff
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 Input3Period Input3PeriodApprox
set_option autoImplicit false
noncomputable section
namespace Input3Localization

theorem shift_rho {k : ℕ} {U : Point → St} (hc : ContinuousOn U Slab) (hper : PeriodicInterior k U)
    {C : ℝ} (hC : 0≤C) (hU : RhoBound k C U) (v : Point) (hv : v 3=0) :
    RhoBound 0 ((1+7*cost 0 k)*C) (fun p => U (p+v)) := by
  obtain ⟨hs,hd⟩ := slab_estimate hc hper hC hU
  have hcost := (cost_pos 0 k).le
  refine ⟨fun p hp => (hs _ (shift_slab hv hp.2)).trans (by nlinarith only [mul_nonneg hcost hC]),?_⟩
  intro p hp q hq h
  have hy : (p+v) 3=p 3 := by rw [Pi.add_apply,hv,add_zero]
  have he : dist (p+v) (q+v)=dist p q := dist_add_right .. 
  have H := hd _ (shift_slab hv hp.2) _ (shift_slab hv hq.2) (by rwa [he,hy])
  rw [he,hy] at H
  exact H.trans (mul_le_mul_of_nonneg_right (by linarith : 7*cost 0 k*C≤(1+7*cost 0 k)*C) (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))

theorem scalar_rho {k : ℕ} {b : Point → ℝ} {K C : ℝ} (hK : 0≤K) (hC : 0≤C)
    (hb : ∀ p∈Q0box k, |b p|≤K) (hL : ∀ p∈Q0box k, ∀ q∈Q0box k, |b p-b q|≤K*dist p q)
    {U : Point → St} (hU : RhoBound k C U) :
    RhoBound k (5*K*C) (fun p => b p • U p) := by
  constructor
  · intro p hp
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hb p hp) (hU.1 p hp) (norm_nonneg _) hK).trans (by nlinarith only [mul_nonneg hK hC])
  · intro p hp q hq hd
    let t := dist p q/p 3
    have h0 : 0≤t := div_nonneg dist_nonneg hp.2.1.le
    have ht : t≤1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have hpow : t≤t^(1/3:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' h0 ht (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)≤1)
    have hd' : dist p q≤4*t^(1/3:ℝ) := by
      calc dist p q=t*p 3 := (div_mul_cancel₀ _ hp.2.1.ne').symm
        _ ≤ t*4 := mul_le_mul_of_nonneg_left hp.2.2.le h0
        _ ≤ _ := by linarith
    have he : b p • U p-b q • U q=b p • (U p-U q)+(b p-b q) • U q := by rw [smul_sub,sub_smul];abel
    change ‖b p • U p-b q • U q‖≤_
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have H := mul_le_mul (hb p hp) (hU.2 p hp q hq hd) (norm_nonneg _) hK
    have H' := mul_le_mul ((hL p hp q hq).trans (mul_le_mul_of_nonneg_left hd' hK))
      (hU.1 q hq) (norm_nonneg _) (by positivity)
    exact (add_le_add H H').trans_eq (by dsimp only [t];ring)

theorem smooth_local_product {k : ℕ} (b : Point → ℝ) (hs : ContDiff ℝ ∞ b) :
    ∃ A : ℝ, 0≤A ∧ ∀ {U : Point → St}, ContinuousOn U Slab → PeriodicInterior k U →
      ∀ {C : ℝ}, 0≤C → RhoBound k C U → ∀ v : Point, v 3=0 →
        RhoBound 0 (A*C) (fun p => b p • U (p+v)) := by
  obtain ⟨K,hK,hb,hl⟩ := compact_coefficients b hs
  have hcost := (cost_pos 0 k).le
  refine ⟨5*K*(1+7*cost 0 k),by positivity,?_⟩
  intro U hc hper C hC hu v hv
  have H := scalar_rho hK (mul_nonneg (by positivity : 0≤1+7*cost 0 k) hC) hb hl (shift_rho hc hper hC hu v hv)
  rwa [←mul_assoc] at H

end Input3Localization
