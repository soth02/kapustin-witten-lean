import Input3SourceCentering
import Input3SourceDomination
import Input3PhysicalJointMoment

set_option autoImplicit false
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3HolderRadial
open Input3LocalFourierL2 Input3HolderJoint Input3HolderSlice
open scoped BigOperators
namespace Input3SourceBand

/-- Literal local part of 920 for all physical rows, on the half-open
fundamental cell with ordinary unnormalized source measure dz ds/s. -/
theorem psi_integrable_band (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h)
    {C : ℝ} (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h)
    {p : Point} (hp : p ∈ KWMW268.Q0box 0)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 2) (hpy : c ≤ p 3) (hpy4 : p 3 ≤ 4-c) :
    IntegrableOn (psi i h p) (heightBand c (4-c)) sourceMeasure := by
  let μ := band c (4-c)
  haveI : SFinite cube := by unfold cube; infer_instance
  have hb : 4-c<4 := by linarith
  have hs (y : ℝ) (hy : y ∈ Icc c (4-c)) : 0 < y ∧ y < 4 :=
    ⟨hc.trans_le hy.1, hy.2.trans_lt hb⟩
  have hsp : p ∈ KWMW272.Slab := ⟨hp.2.1,hp.2.2⟩
  obtain ⟨H,_,hdiff⟩ := centered_holder hh hC hR hp hc hb
  let W (k l : Fin 24) := weighted (p 3) (fun y => entryNorm i (p 3) y k l)
  have hW (k l : Fin 24) : Integrable (W k l) (μ.prod cube) :=
    (joint_both c hc hc2 hpy hpy4 i k l).2
  have hdom := (integrable_finset_sum Finset.univ (fun k _ =>
    integrable_finset_sum Finset.univ (fun l _ => hW k l))).const_mul H
  have hψ := psi_measurable i h hh p
  have hm : Measurable (fun z : ℝ × Space => psi i h p (centered p z.1 z.2)) :=
    hψ.comp (continuous_centered p).measurable
  have hgood : ∀ᵐ y ∂μ, y ∈ (Icc c (4-c) \ {p 3}) :=
    (ae_restrict_mem (μ := volume) measurableSet_Icc).and
      (ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y : ℝ ∂volume, y ≠ p 3))
  have hr : ∀ᵐ z ∂μ.prod cube,
      z ∈ (Icc c (4-c) \ {p 3}) ×ˢ CubeOrthogonality1160.Q 3 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ((measurableSet_Icc.diff (measurableSet_singleton _)).prod
      (CubeOrthogonality1160.measurableSet_Q _))).mpr
    filter_upwards [hgood] with y hy
    filter_upwards [ae_restrict_mem (μ := volume) (CubeOrthogonality1160.measurableSet_Q 3)] with r hh
    exact ⟨hy,hh⟩
  have hcenter : Integrable (fun z : ℝ × Space => psi i h p (centered p z.1 z.2)) (μ.prod cube) := by
    apply hdom.mono' hm.aestronglyMeasurable
    filter_upwards [hr] with z hz
    obtain ⟨hy,hr⟩ := hz
    obtain ⟨h1,h2⟩ := hs z.1 hy.1
    have hpne : p 3 ≠ z.1 := Ne.symm hy.2
    apply (centered_action i hsp h1 h2 hpne z.2 (hdiff z.1 hy.1 z.2 hr)).trans_eq
    change (∑ k, ∑ l, _ * (H * _)) = H * ∑ k, ∑ l, W k l z
    simp only [Finset.mul_sum,W,weighted]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  apply source hc hb hψ
  apply (integrable_prod_iff (hψ.comp continuous_pt.measurable).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hgood] with y hy
    obtain ⟨h1,h2⟩ := hs y hy.1
    apply CubeOrthogonality1160.integrableOn_Q_of_continuous
    apply continuous_iff_continuousOn_univ.mpr
    apply (psi_continuousOn i h hh p).comp (continuous_pt.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    exact fun _ _ => ⟨hsp,(pt_slab _ _).mpr ⟨h1,h2⟩,
      (guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using (Ne.symm hy.2 : p 3 ≠ y)))⟩
  · apply ((integrable_prod_iff hm.aestronglyMeasurable).mp hcenter).2.congr
    filter_upwards [hgood] with y hy
    obtain ⟨h1,h2⟩ := hs y hy.1
    exact (centered_norm_integral i hh hP hsp h1 h2 (Ne.symm hy.2)).symm

/-- The compact source band need not contain the evaluation height. -/
theorem psi_integrable_compactBand (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h)
    {C : ℝ} (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h)
    {p : Point} (hp : p ∈ KWMW268.Q0box 0)
    {a b : ℝ} (ha : 0 < a) (hb : b < 4) :
    IntegrableOn (psi i h p) (heightBand a b) sourceMeasure := by
  let c := min (min a (4-b)) (min (p 3) (min (4-p 3) 1))
  have hc : 0 < c := lt_min (lt_min ha (sub_pos.mpr hb))
    (lt_min hp.2.1 (lt_min (sub_pos.mpr hp.2.2) zero_lt_one))
  have H : (c ≤ a ∧ c ≤ 4-b) ∧ c ≤ p 3 ∧ c ≤ 4-p 3 ∧ c ≤ 1 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  apply (psi_integrable_band i h hh hP hC hR hp c hc (by linarith [H.2.2.2]) H.2.1
    (by linarith [H.2.2.1])).mono_set
  intro q hq
  exact ⟨H.1.1.trans hq.1,hq.2.trans (by linarith [H.1.2])⟩

end Input3SourceBand
