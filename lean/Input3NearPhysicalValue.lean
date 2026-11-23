import Input3NearMovingBounds
import Input3NearShells

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem weight_profile (p : Point) (hy : 0 < p 3) (e a b : ℝ) :
    annularWeight p e a b = Input3NearVolume.profile p (Input3NearVolume.bandPower a b e) := by
  funext q
  have h : (p 3)^(-3:ℝ) = ((p 3)^3)⁻¹ := by
    rw [Real.rpow_neg hy.le]
    exact congrArg Inv.inv (Real.rpow_natCast (p 3) 3)
  by_cases hc : rT p q/p 3 ∈ Ioc a b <;>
    simp [annularWeight,Input3NearVolume.profile,Input3NearVolume.bandPower,hc,h]

theorem ball_integral {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p : Point} (hp : p ∈ KWMW268.Q0box 0)
    (E : Set Point) (hm : MeasurableSet E) {R : ℝ} (hR : 0 < R) (hr : R ≤ 3/64)
    (hE : ∀ q ∈ E, rT p q/p 3 ≤ R) :
    ‖∫ q in E, applyKernel (near ζ i) H p q ∂sourceMeasure‖ ≤ 192*A*NN H*R^(1/3:ℝ) := by
  have hto : shellWeight p (-4+1/3) R = Input3NearVolume.profile p
      (Input3NearVolume.bandPower 0 R (-4+1/3)) := weight_profile p hp.2.1 _ _ _
  obtain ⟨hi,hv⟩ := Input3NearVolume.near p hp.2.1 R hR hr
  rw [← hto] at hi hv
  have hfac : 0 ≤ 2*A*NN H := mul_nonneg (by linarith [hA.1]) (bounds hb).1
  have he : ∀ᵐ q ∂sourceMeasure, ‖E.indicator (applyKernel (near ζ i) H p) q‖ ≤
       (2*A*NN H)*shellWeight p (-4+1/3) R q := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    by_cases h : q ∈ E
    · rw [indicator_of_mem h]; exact near_ball_bound hζ hA i hc hP hb hp hq (hE _ h)
    · rw [indicator_of_not_mem h,norm_zero]
      apply mul_nonneg hfac
      exact indicator_nonneg (fun t ht => mul_nonneg (Real.rpow_nonneg hp.2.1.le _) (Real.rpow_nonneg ht.1.le _)) _
  have res := norm_integral_le_of_norm_le (hi.const_mul _) he
  rw [integral_indicator hm,integral_const_mul] at res
  exact res.trans ((mul_le_mul_of_nonneg_left hv hfac).trans_eq (by ring))

theorem near_value {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    ‖part (near ζ i) H p‖ ≤ 384*A*NN H := by
  let E := {q : Point | rT p q/p 3 ≤ 1/32}
  have hm : MeasurableSet E := measurableSet_le ((Input3SourceCutoffs.measurable_radius p).div_const _) measurable_const
  have h := ball_integral hζ hA i hc hP hb hp E hm (by norm_num : (0:ℝ)<1/32) (by norm_num) (fun _ he => he)
  have eq : E.indicator (applyKernel (near ζ i) H p) = applyKernel (near ζ i) H p := by
    funext q
    by_cases hq : q ∈ E
    · exact indicator_of_mem hq _
    · rw [indicator_of_not_mem hq]
      have hz : near ζ i p q = 0 := by
        by_contra hn
        exact hq (near_support hζ i p q hn).2.le
      simp [applyKernel,hz]
  rw [← integral_indicator hm,eq] at h
  have he : (1/32:ℝ)^(1/3:ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg (by linarith [hA.1] : 0 ≤ 192*A) (bounds hb).1),
    mul_nonneg hA.1 (bounds hb).1]

end Input3Shell
