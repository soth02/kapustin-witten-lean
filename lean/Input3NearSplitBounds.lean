import Input3MovingTruncation

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

noncomputable def movingTerm (K : Point → Point → Op) (H : Point → KWFmu370.St) (p p' q : Point) :=
  (K p q-K p' q) (H q-H p)

theorem exterior_integral {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p p' : Point}
    (hp : p ∈ KWMW268.Q0box 0) (hp' : p' ∈ KWMW268.Q0box 0) {D : ℝ} (hD : D = rT p p')
    (hd : 0 < D) (hs : D ≤ p 3/1024) :
    ‖∫ q in outside p D, movingTerm (near ζ i) H p p' q ∂sourceMeasure‖ ≤
      96*A*NN H*(D/p 3)^(1/3:ℝ) := by
  let δ := D/p 3
  obtain ⟨hδ,hδu,_,_,_⟩ := shift_scales hp hp' hd hD hs
  have Hm := Input3NearVolume.middle p hp.2.1 (4*δ) (3/64) (by dsimp [δ]; positivity)
    (by change δ≤1/1024 at hδu; linarith) le_rfl
  let W := annularWeight p (-5+1/3) (4*δ) (3/64)
  have hw : Integrable W sourceMeasure := by
    dsimp only [W]; rw [weight_profile p hp.2.1]; exact Hm.1
  have hfac : 0 ≤ 2*A*NN H := mul_nonneg (by linarith [hA.1]) (bounds hb).1
  have hq : ∀ᵐ q ∂sourceMeasure, ‖(outside p D).indicator (movingTerm (near ζ i) H p p') q‖ ≤
      (2*A*NN H*δ)*W q := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    by_cases hn : q ∈ outside p D
    · rw [indicator_of_mem hn]
      subst D
      exact near_move_bound hζ hA i hc hP hb hp hp' hq hd hs hn
    · rw [indicator_of_not_mem hn,norm_zero]
      exact mul_nonneg (mul_nonneg hfac hδ.le) (indicator_nonneg (fun t ht => mul_nonneg (Real.rpow_nonneg hp.2.1.le _)
        (Real.rpow_nonneg (by have h : 4*δ < t := ht.1; linarith) _)) _)
  have h := norm_integral_le_of_norm_le (hw.const_mul _) hq
  rw [integral_indicator (outside_meas ..),integral_const_mul] at h
  have hu := Input3NearVolume.middle_delta p hp.2.1 δ hδ hδu
  change _ ≤ (2*A*NN H*δ)*∫ q, annularWeight p (-5+1/3) (4*δ) (3/64) q ∂sourceMeasure at h
  rw [weight_profile p hp.2.1,mul_assoc] at h
  apply h.trans
  exact (mul_le_mul_of_nonneg_left hu hfac).trans_eq (by dsimp [δ]; ring)

theorem inside_integrals {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p p' : Point}
    (hp : p ∈ KWMW268.Q0box 0) (hp' : p' ∈ KWMW268.Q0box 0) {D : ℝ} (hD : D = rT p p')
    (hd : 0 < D) (hs : D ≤ p 3/1024) :
    let E := (outside p D)ᶜ
    let M := 384*A*NN H*(D/p 3)^(1/3:ℝ)
    ‖∫ q in E, applyKernel (near ζ i) H p q ∂sourceMeasure‖ ≤ M ∧
    ‖∫ q in E, applyKernel (near ζ i) H p' q ∂sourceMeasure‖ ≤ M := by
  intro E M
  let δ := D/p 3
  obtain ⟨hδ,_,_,hscale,hcap⟩ := shift_scales hp hp' hd hD hs
  have hm : MeasurableSet E := (outside_meas p D).compl
  have each (c : Point) (h : c ∈ KWMW268.Q0box 0) (h' : ∀ q ∈ E, rT c q/c 3 ≤ 8*δ) :
      ‖∫ q in E, applyKernel (near ζ i) H c q ∂sourceMeasure‖ ≤ M := by
    have e := ball_integral hζ hA i hc hP hb h E hm (show 0 < 8*δ by change 0 < δ at hδ; positivity) hcap h'
    exact e.trans ((mul_le_mul_of_nonneg_left (eight_root hδ.le) (mul_nonneg (by linarith [hA.1]) (bounds hb).1)).trans_eq (by dsimp [δ,M]; ring))
  constructor
  · apply each p hp
    intro q hq
    have hq' : rT p q ≤ 4*D := le_of_not_gt hq
    dsimp [δ]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hp.2.1.le
  · apply each p' hp'
    intro q hq
    have hq' : rT p q ≤ 4*D := le_of_not_gt hq
    have ht := radius_triangle p' p q
    rw [radius_symm p' p,← hD] at ht
    exact (div_le_div_of_nonneg_right (show rT p' q ≤ 5*D by linarith) hp'.2.1.le).trans (by rwa [← mul_div_assoc] at hscale)

end Input3Shell
