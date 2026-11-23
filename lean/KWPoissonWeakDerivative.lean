import KWPoissonCompactTranslation
import KWPoissonLocalGain

noncomputable section
open Filter Set MeasureTheory Metric KWCoordinateLaplacian KWRLap453 KWPoisson KWScalarBox KWBoxLinear
open scoped Topology ContDiff
set_option autoImplicit false
namespace KWPoissonBootstrap

theorem lap_translate (φ : Point→ℝ) (a x : Point) :
    classicalLap (fun z=>φ (z-a)) x = classicalLap φ (x-a) := by
  have h : fderiv ℝ (fun z=>φ (z-a)) = fun z=> fderiv ℝ φ (z-a) := funext (fun _=>fderiv_comp_sub a)
  simp only [classicalLap,h,fderiv_comp_sub]

theorem cont_dir {O : Set Point} (ho : IsOpen O) {u : Point→ℝ} (hu : ContDiffOn ℝ 1 u O) (v : Point) :
    ContinuousOn (dir v u) O := by
  intro x hx
  exact (((hu.contDiffAt (ho.mem_nhds hx)).fderiv_right (show (0:WithTop ℕ∞)+1≤1 by norm_num)).clm_apply
      (contDiffAt_const (c:=v))).continuousAt.continuousWithinAt

private theorem support_translate (φ : Point→ℝ) (a : Point) :
    tsupport (fun x=>φ (x-a)) ⊆ (fun x=>x-a) ⁻¹' tsupport φ :=
  closure_minimal (fun _ h=>subset_tsupport _ h) (isClosed_closure.preimage (continuous_id.sub (continuous_const (y:=a))))

private theorem shifted_test {O : Set Point} {u g : Point→ℝ} (hw : WeakOn O u g)
    {φ : Point→ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (a : Point)
    (hT : ∀ x∈tsupport φ,x+a∈O) :
    (∫ x, u (x+a)*classicalLap φ x-g (x+a)*φ x)=0 := by
  have hs : tsupport (fun x=>φ (x-a))⊆O := by
    intro x hx
    simpa only [sub_add_cancel] using hT _ (support_translate φ a hx)
  have hc' : HasCompactSupport (fun x=>φ (x-a)) := by
    simpa only [sub_eq_add_neg] using hc.comp_homeomorph (Homeomorph.addRight (-a))
  letI : (volume : Measure Point).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
    infer_instance
  have h := hw (fun x=>φ (x-a)) (hφ.comp (contDiff_id.sub contDiff_const)) hc' hs
  rw [←integral_add_right_eq_self _ a] at h
  simpa only [lap_translate,add_sub_cancel_right] using h

/-- Differentiating the original weak law keeps the same twice-differentiable tests. -/
theorem weak_dir {O : Set Point} (ho : IsOpen O) {u g : Point→ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hg : ContDiffOn ℝ 1 g O) (hw : WeakOn O u g) (v : Point) :
    WeakOn O (dir v u) (dir v g) := by
  intro φ hφ hc hs
  let K := tsupport φ
  let a := classicalLap φ
  have hac : Continuous a := lap_cont hφ
  have hremove (F G : Point→ℝ) :
      (∫ x in K,F x*a x-G x*φ x) = ∫ x,F x*a x-G x*φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [a,lap_zero_off hx,image_eq_zero_of_nmem_tsupport hx,mul_zero,sub_zero]
  obtain ⟨D,_,hDO,ε,hε,hTube⟩ := shift_tube ho hc hs v
  let H := fun t:ℝ => (∫ x in K,u (x+t • v)*a x)-(∫ x in K,g (x+t • v)*φ x)
  have hH : H=ᶠ[𝓝 (0:ℝ)] (fun _=>0) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with t ht
    have hm : MapsTo (fun x=>x+t • v) K O := fun x hx=>hDO (hTube t ht x hx)
    have hu' := ((hu.continuousOn.comp (continuous_id.add (continuous_const (y:=t • v))).continuousOn hm).mul hac.continuousOn).integrableOn_compact (μ:=volume) hc
    have hg' := ((hg.continuousOn.comp (continuous_id.add (continuous_const (y:=t • v))).continuousOn hm).mul hφ.continuous.continuousOn).integrableOn_compact (μ:=volume) hc
    change Integrable (fun x=>u (x+t • v)*a x) (volume.restrict K) at hu'
    change Integrable (fun x=>g (x+t • v)*φ x) (volume.restrict K) at hg'
    change (_-_) = 0
    rw [←integral_sub hu' hg',hremove (fun x=>u (x+t • v)) (fun x=>g (x+t • v))]
    exact shifted_test hw hφ hc _ hm
  have hh := (compact_shift_deriv ho hc hs hu a hac.continuousOn v).sub
    (compact_shift_deriv ho hc hs hg φ hφ.continuous.continuousOn v)
  have hz : HasDerivAt H 0 0 := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hH
  have eq := hh.unique hz
  have i1 := (((cont_dir ho hu v).mono hs).mul hac.continuousOn).integrableOn_compact (μ:=volume) hc
  have i2 := (((cont_dir ho hg v).mono hs).mul hφ.continuous.continuousOn).integrableOn_compact (μ:=volume) hc
  rw [←integral_sub i1 i2,hremove] at eq
  exact eq

end KWPoissonBootstrap
