import Input3PeriodRhoTransport
import Input3PeriodicSlabHolder
import Input3PeriodEnergy
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 Input3Period
open Input3PeriodApprox
set_option autoImplicit false
noncomputable section
namespace Input3Localization

theorem contraction (k : ℕ) (p q : Point) : dist (dilate k 0 p) (dilate k 0 q)≤dist p q := by
  have hr := ratio_pos k 0
  have hr1 : ratio k 0≤1 := (div_le_one (a_pos k)).mpr (by simp [a])
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.lastCases (dist_le_pi_dist p q 3) (fun j => ?_) i
  rw [front,front,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hr]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (dist_le_pi_dist p q j.castSucc)

/-- The entire slab inherits the actual relative-height increment with one fixed
constant for the period, including pairs whose connecting segment crosses a chart seam. -/
theorem slab_estimate {k : ℕ} {U : Point → St} (hc : ContinuousOn U Slab) (hp : PeriodicInterior k U)
    {C : ℝ} (hC : 0≤C) (h : RhoBound k C U) :
    (∀ p∈Slab, ‖U p‖≤C) ∧ ∀ p∈Slab, ∀ q∈Slab, dist p q≤p 3/2 →
      ‖U p-U q‖≤(7*cost 0 k*C)*(dist p q/p 3)^(1/3:ℝ) := by
  let V := U ∘ dilate 0 k
  have hcV : ContinuousOn V Slab := hc.comp (continuous_dilate 0 k).continuousOn (slab_map 0 k)
  have hpV : PeriodicInterior 0 V := periodic hp
  have hv : ∀ p∈Q0box 0, ‖V p‖≤C := fun p hq => h.1 _ (cell_map 0 k hq)
  have he (p : Point) : V (dilate k 0 p)=U p := congrArg U (reverse k 0 p)
  constructor
  · intro p hs
    rw [←he p];exact KWFprimeBoxSlab265.boxToSlab_holds V C hcV hpV hv _ (slab_map k 0 hs)
  · intro p hs q ht hd
    have H := rho_dilate 0 hC h
    have hD := contraction k p q
    have hin : dist (dilate k 0 p) (dilate k 0 q)≤dilate k 0 p 3/2 := hD.trans hd
    have HB : 0≤cost 0 k*C := mul_nonneg (cost_pos 0 k).le hC
    have H1 := Input3PeriodicHolder.global_increment hcV hpV HB H (slab_map k 0 hs) (slab_map k 0 ht) hin
    rw [he,he,height] at H1
    apply H1.trans
    rw [mul_assoc (7:ℝ) (cost 0 k) C]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dist_nonneg hs.1.le)
      (div_le_div_of_nonneg_right hD hs.1.le) (by norm_num)) (mul_nonneg (by norm_num) HB)

end Input3Localization
