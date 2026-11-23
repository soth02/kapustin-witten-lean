import Input3NearPhysicalValue
import Input3Written330Shells

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem near_measurable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p : Point) :
    Measurable (near ζ i p) := by
  classical
  let E := {q : Point | Guard p q}
  have hc : ContinuousOn (physical i p) E :=
    (Input3PhysicalKernel.continuousOn i).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  have hm := hc.measurable_piecewise (continuousOn_const (c:=(0:Op))) (guardSection_measurable p)
  have he : E.piecewise (physical i p) (fun _ => 0) = physical i p := by
    funext q
    by_cases hq : Guard p q <;> simp [piecewise,E,hq,offGuard]
  rw [he] at hm
  exact (hζ.1.continuous.measurable.comp ((Input3SourceCutoffs.measurable_radius p).div_const _)).smul hm

theorem matrix_annulus {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {p : Point} (hp : p ∈ KWMW268.Q0box 0) (E : Set Point) (hE : MeasurableSet E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 3/64)
    (hr : ∀ q ∈ E, near ζ i p q ≠ 0 → rT p q/p 3 ∈ Ioc a b) :
    IntegrableOn (near ζ i p) E sourceMeasure ∧
    ‖∫ q in E, near ζ i p q ∂sourceMeasure‖ ≤ A *
      ∫ q, Input3NearVolume.profile p (Input3NearVolume.bandPower a b (-4)) q ∂sourceMeasure := by
  have hy := pos3 hp
  have hi := (Input3NearVolume.annulus p hy a b ha hab hb).1
  have hm : AEStronglyMeasurable (E.indicator (near ζ i p)) sourceMeasure :=
    ((near_measurable hζ i p).indicator hE).aestronglyMeasurable
  have he : ∀ᵐ q ∂sourceMeasure, ‖E.indicator (near ζ i p) q‖ ≤
      A*Input3NearVolume.profile p (Input3NearVolume.bandPower a b (-4)) q := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    rw [← weight_profile p hy]
    let t := rT p q/p 3
    have hn : 0 ≤ A*annularWeight p (-4) a b q := mul_nonneg hA.1
      (indicator_nonneg (fun r hr => mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (ha.trans hr.1).le _)) _)
    by_cases hmem : q ∈ E
    · rw [indicator_of_mem hmem]
      by_cases hk : near ζ i p q = 0
      · rw [hk,norm_zero]; exact hn
      · have ht := hr q hmem hk
        have hpos := ha.trans ht.1
        have e : t^(-nu i) ≤ t^(-4:ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_ge hpos (by have hh : t ≤ b := ht.2; linarith)
          unfold nu; split_ifs <;> norm_num
        have hz := (hA.2 i p q hp.2 hq.2 (near_support hζ i p q hk).1).1
        unfold annularWeight
        rw [indicator_of_mem ht]
        exact hz.trans ((mul_le_mul_of_nonneg_left e (mul_nonneg hA.1 (Real.rpow_nonneg hy.le _))).trans_eq (by ring))
    · rw [indicator_of_not_mem hmem,norm_zero]; exact hn
  refine ⟨(integrable_indicator_iff hE).mp ((hi.const_mul A).mono' hm he),?_⟩
  have h := norm_integral_le_of_norm_le (hi.const_mul A) he
  rwa [integral_indicator hE,integral_const_mul] at h

theorem trunc_measurable (p : Point) (D : ℝ) : MeasurableSet {q | D < rT p q} :=
  measurableSet_lt measurable_const (Input3SourceCutoffs.measurable_radius p)

theorem truncated_integrable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {p : Point} (hp : p ∈ KWMW268.Q0box 0) {e : ℝ} (he : 0 < e) :
    IntegrableOn (near ζ i p) {q | e*p 3 < rT p q} sourceMeasure := by
  let a := min e (1/64)
  apply (matrix_annulus hζ hA i hp _ (trunc_measurable ..) (show 0<a from lt_min he (by norm_num))
    (show a < 1/32 from (min_le_right ..).trans_lt (by norm_num)) (by norm_num) ?_).1
  intro q hq hk
  exact ⟨(min_le_left ..).trans_lt ((lt_div_iff₀ (pos3 hp)).mpr hq),(near_support hζ i p q hk).2.le⟩

end Input3Shell
