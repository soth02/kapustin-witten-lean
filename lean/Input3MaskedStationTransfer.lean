import Input3MaskedLocalTransfer
open Set Filter KWTargetPerturbation KWA3HolderSpace KWMW268 KWMW272 KWGraph545 KWFmu370
open Input3AllPeriodSeparation (Space)
open Input3ContinuousWindow (box window)
open Input3PhysicalKernel (pt pt_height)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedJets

theorem local_state_bounds {V G : Point→St} {Γ : Set Point} (hΓ : HeightPatch Γ)
    (hD : DifferentiableOn ℝ V Slab) (hp : PeriodicInterior 0 V) (hc : ContinuousOn G Slab)
    (he : EqOn (lphysSlab V) G (Q0box 0)) (H : LocalRows V G Γ) :
    ∃ B L r : ℝ, 0≤B ∧ 0≤L ∧ 0<r ∧
      (∀ p∈Γ, ‖V p‖≤B*p 3) ∧
      ∀ p∈Γ, ∀ q∈Γ, dist p q<r → dist p q≤p 3/2 → ‖V p-V q‖≤L*dist p q := by
  obtain ⟨d,B,hd,hB,H⟩ := H
  let L := 4*(B+1)
  have hL : 0≤L := by dsimp only [L];linarith
  have slab {p : Point} (hx : p∈Γ) : p∈Slab := ⟨(hΓ p hx).1,(hΓ p hx).2.trans_lt (by norm_num)⟩
  refine ⟨B,L,d/8,hB,hL,by positivity,?_,?_⟩
  · intro p hpg
    have h0 := (hΓ p hpg).1
    apply transfer_value hD.continuousOn hp (slab hpg) (mul_nonneg hB h0.le)
    intro l
    refine ⟨Metric.ball 0 d,Metric.ball_mem_nhds _ hd,?_⟩
    filter_upwards [H p hpg (p 3) h0] with T hT r hr
    have hr' : ‖r‖<d := by simpa only [Metric.mem_ball,dist_zero_right] using hr
    have hy := shifted_height p r
    have hs : shifted p r∈Slab := ⟨hy ▸ h0,hy ▸ (slab hpg).2⟩
    have h := hT _ hs ((shift_bound p r).trans_lt hr') hy.ge (hy.le.trans ((hΓ p hpg).2.trans (by norm_num))) l
    exact ((value_row _ _ _ _ _) ▸ h.1 0).trans_eq (by rw [hy])
  · intro p hpg q hqg hdist hhalf
    have hy := (hΓ p hpg).1
    let R := min (d/2) (3*(p 3)/4)
    let a := p 3/4
    let ρ := min (d/8) (p 3/8)
    have ha : 0<a := by dsimp only [a];positivity
    have hρ : 0<ρ := lt_min (by positivity) (by positivity)
    have good (w : Point) (hw : w∈Metric.closedBall p R) :
        w∈Slab ∧ dist w p<d ∧ a≤w 3 ∧ w 3≤2 := by
      have hr := Metric.mem_closedBall.mp hw
      have d1 := hr.trans (min_le_left ..)
      have d2 := hr.trans (min_le_right ..)
      have hY : |w 3-p 3|≤dist w p := by simpa only [dist_eq_norm,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (w-p) (3:Fin 4)
      obtain ⟨h1,h2⟩ := abs_le.mp hY
      have hb := (hΓ p hpg).2
      refine ⟨⟨by linarith,by linarith⟩,by linarith,?_,by linarith⟩
      dsimp only [a];linarith
    apply transfer_pair hD.continuousOn hp (slab hpg) (slab hqg) (mul_nonneg hL dist_nonneg)
    intro l
    refine ⟨Metric.ball 0 ρ,Metric.ball_mem_nhds _ hρ,?_⟩
    filter_upwards [H p hpg a ha] with T hT r hr
    have hr' : ‖r‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hr
    have r1 := hr'.trans_le (min_le_left ..)
    have r2 := hr'.trans_le (min_le_right ..)
    have In1 : shifted p r∈Metric.closedBall p R := by
      apply Metric.mem_closedBall.mpr
      apply (shift_bound p r).trans (le_min (by linarith) (by linarith))
    have In2 : shifted q r∈Metric.closedBall p R := by
      apply Metric.mem_closedBall.mpr
      apply (dist_triangle _ q p).trans
      rw [dist_comm q p]
      have := shift_bound q r
      exact le_min (by linarith) (by linarith)
    have D (w : Point) (hw : w∈Metric.closedBall p R) := read_diff hD hp hc he
      (box T) (fun n => (window T n:ℂ)) l (good w hw).1
    have K (w : Point) (hw : w∈Metric.closedBall p R) : ‖fderiv ℝ (masked T V l) w‖≤L := by
      obtain ⟨hs,hx,ha',h2⟩ := good w hw
      obtain ⟨br,bs⟩ := hT w hs hx ha' h2 l
      exact (jet_bounds hD hp hc he (box T) _ l hs hB br bs).2
    have hh := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le (f:=masked T V l) D K In1 In2
    have dd : ‖shifted q r-shifted p r‖=dist p q := by rw [←dist_eq_norm,shifted_dist,dist_comm]
    rw [dd,norm_sub_rev] at hh
    exact hh

/-- All finite-mask estimates are consumed by the precise all-period station. -/
theorem ordinary_of_rows
    (rows : ∀ (V G : Point→St) (Γ : Set Point) (d : ℝ), 0<d → HeightPatch Γ →
      DifferentiableOn ℝ V Slab → PeriodicInterior 0 V → ContinuousOn G Slab →
      MeasureTheory.IntegrableOn G (Q0box 0) → EqOn (lphysSlab V) G (Q0box 0) →
      (∀ p∈Γ, ∀ q∈Slab, dist q p<d → G q=0 ∧ q∈Q0box 0) →
      Input3LocalGreen.GreenReadout V G → LocalRows V G Γ) :
    ∀ ν : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus ν := by
  apply Input3LocalGreen.ordinary_of_period_six_bounds
  intro V G Γ d hd hΓ hD hper hc hI he hT hR
  exact local_state_bounds hΓ hD hper hc he (rows V G Γ d hd hΓ hD hper hc hI he hT hR)

end Input3MaskedJets
