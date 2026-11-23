import Input3OneSidedFarMoments
import Input3FarActionNorm
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWFprime255 Input3PhysicalKernel Input3Shell
open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

noncomputable def farSource (μ : ℝ) (ζ : ℝ → ℝ) (i : Fin 5) (H : Point → KWFmu370.St) (p : Point) :=
  ∫ q, Input3OneSidedFar.row μ ζ i p q (H q) ∂sourceMeasure

theorem source_asm {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab) :
    AEStronglyMeasurable H sourceMeasure := by
  classical
  have hm : Measurable (KWMW272.Slab.piecewise H (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const KWMW272.Slab_open.measurableSet
  apply hm.aestronglyMeasurable.congr
  filter_upwards [Input3FiniteDimg.ae_cell] with q hq
  simp [Set.piecewise,show q∈KWMW272.Slab from hq.2]

theorem far_integrable {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab) (hb : ChartBdd H)
    {p : Point} (hp : p∈KWMW272.Slab) :
    Integrable (fun q => Input3OneSidedFar.row μ ζ i p q (H q)) sourceMeasure := by
  obtain ⟨_,_,T⟩ := Input3OneSidedFar.moments hm hm' hζ
  obtain ⟨_,hR⟩ := bounds hb
  let K := Input3OneSidedFar.row μ ζ i p
  have hK := Input3OneSidedFar.row_measurable hζ μ i p
  have ev : Continuous (fun z : Input3Shell.Op × KWFmu370.St => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hs : AEStronglyMeasurable (fun q => K q (H q)) sourceMeasure :=
    ev.comp_aestronglyMeasurable (hK.aestronglyMeasurable.prodMk (source_asm hc))
  apply (((T i p hp).1.1).mul_const (NN H)).mono' hs
  filter_upwards [Input3FiniteDimg.ae_cell] with q hq
  exact ((K q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR.1 q hq) (norm_nonneg _))

theorem far_source_norm {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (H : Point → KWFmu370.St), ContinuousOn H KWMW272.Slab →
    ChartBdd H → ChartBdd (farSource μ ζ i H) ∧ NN (farSource μ ζ i H)≤C*NN H := by
  obtain ⟨B,hB,T⟩ := Input3OneSidedFar.moments hm hm' hζ
  refine ⟨35*B,by positivity,?_⟩
  intro i H hc hb
  obtain ⟨hN,hR⟩ := bounds hb
  let K := Input3OneSidedFar.row μ ζ i
  have hval (p : Point) (hp : p∈KWMW268.Q0box 0) : ‖farSource μ ζ i H p‖≤B*NN H := by
    have hi := (T i p hp.2).1
    have ha : ∀ᵐ q ∂sourceMeasure, ‖K p q (H q)‖≤‖K p q‖*NN H := by
      filter_upwards [Input3FiniteDimg.ae_cell] with q hq
      exact ((K p q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR.1 q hq) (norm_nonneg _))
    have h := norm_integral_le_of_norm_le (hi.1.mul_const (NN H)) ha
    rw [integral_mul_const] at h
    exact h.trans (mul_le_mul_of_nonneg_right hi.2 hN)
  have hTr := chart_transfer (farSource μ ζ i H) (v:=B*NN H) (w:=B*NN H)
    (mul_nonneg hB.le hN) (mul_nonneg hB.le hN) hval (by
    intro p hp p' hp' _ hd hs
    obtain ⟨hi,hmov⟩ := (T i p hp.2).2 p' hp'.2 hd hs
    have ha : ∀ᵐ q ∂sourceMeasure, ‖K p q (H q)-K p' q (H q)‖≤‖K p q-K p' q‖*NN H := by
      filter_upwards [Input3FiniteDimg.ae_cell] with q hq
      exact ((K p q-K p' q).le_opNorm (H q)).trans (mul_le_mul_of_nonneg_left (hR.1 q hq) (norm_nonneg _))
    unfold farSource
    rw [←integral_sub (far_integrable hm hm' hζ i hc hb hp.2) (far_integrable hm hm' hζ i hc hb hp'.2)]
    have h := norm_integral_le_of_norm_le (hi.mul_const (NN H)) ha
    rw [integral_mul_const] at h
    exact (h.trans (mul_le_mul_of_nonneg_right hmov hN)).trans_eq (by simp only [id_eq];ring))
  exact ⟨hTr.1,hTr.2.trans_eq (by ring)⟩

end Input3OneSidedAction