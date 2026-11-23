import Input3OneSidedNearIdentity
import Input3PhysicalC5Transfer
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWFprime255
open Input3PhysicalKernel Input3Shell MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

theorem far_identity (μ : ℝ) (ζ : ℝ → ℝ) (i : Fin 5) (H : Point → KWFmu370.St) (p q : Point) :
    centered (far ζ i) μ H p q = applyKernel (far ζ i) H p q +
      Input3OneSidedFar.row μ ζ i p q (H q)-Input3OneSidedFar.row 0 ζ i p q (H q) := by
  simp only [centered,applyKernel,Input3OneSidedFar.row,Input3OneSidedFar.factor,Real.rpow_zero,
    one_smul,ContinuousLinearMap.smul_apply,map_sub,map_smul]
  abel

theorem centered_far {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hPer : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p : Point} (hp : p∈KWMW268.Q0box 0) :
    Integrable (centered (far ζ i) μ H p) sourceMeasure ∧
    centeredPart (far ζ i) μ H p = part (far ζ i) H p + farSource μ ζ i H p - farSource 0 ζ i H p := by
  have hi := (split_integrable hζ i H hc hPer hb hp).2.1
  have hw := far_integrable hm hm' hζ i hc hb hp.2
  have hz := far_integrable (μ:=0) (by norm_num) (by norm_num) hζ i hc hb hp.2
  constructor
  · exact (((hi.add hw).sub hz).congr (Filter.Eventually.of_forall (fun q => (far_identity μ ζ i H p q).symm)))
  · unfold centeredPart part farSource
    simp_rw [far_identity]
    have eq := integral_sub (hi.add hw) hz
    simp only [Pi.add_apply] at eq
    rw [eq,integral_add hi hw]

theorem neg_bounds {H : Point → KWFmu370.St} (h : ChartBdd H) :
    ChartBdd (-H) ∧ NN (-H) ≤ 2*NN H := by
  obtain ⟨hN,HR⟩ := bounds h
  have b := norm_of_bounds (H:=-H) hN hN (fun p hp => by simpa only [Pi.neg_apply,norm_neg] using HR.1 p hp)
    (by
      intro p hp q hq hd hs
      change ‖-H p- -H q‖≤_
      rw [show -H p- -H q= -(H p-H q) by abel,norm_neg]
      exact HR.2 p hp q hq hs)
  exact ⟨b.1,b.2.trans_eq (by ring)⟩

theorem far_centered_norm {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (H : Point → KWFmu370.St), ContinuousOn H KWMW272.Slab →
    KWGraph545.PeriodicInterior 0 H → ChartBdd H →
    ChartBdd (centeredPart (far ζ i) μ H) ∧ NN (centeredPart (far ζ i) μ H)≤C*NN H := by
  obtain ⟨B,h⟩ := Input3EntireFarMoments.far_moments hζ
  obtain ⟨C,hC,HC⟩ := far_source_norm hm hm' hζ
  obtain ⟨D,hD,HD⟩ := far_source_norm (μ:=0) (by norm_num) (by norm_num) hζ
  have hB := h.1
  refine ⟨78*B+C+2*D,by positivity,?_⟩
  intro i H hc hPer hb
  let F := part (far ζ i) H
  let G := farSource μ ζ i H
  let J := farSource 0 ζ i H
  obtain ⟨hF,bF⟩ := far_norm hζ h i H hc hPer hb
  obtain ⟨hG,bG⟩ := HC i H hc hb
  obtain ⟨hJ,bJ⟩ := HD i H hc hb
  have hn := neg_bounds hJ
  have hsum := bdd_add (bdd_add hF hG) hn.1
  have he : EqOn (centeredPart (far ζ i) μ H) (F+G+(-J)) (KWMW268.Q0box 0) := by
    intro p hp
    simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using (centered_far hm hm' hζ i hc hPer hb hp).2
  refine ⟨MWLitLprimeCLM775.bdd_of_rho (bounds hsum).1 (KWXprimeU1.RhoBound_congr he.symm (bounds hsum).2),?_⟩
  rw [NN_congr he]
  apply (KWXprimeNorm295.NN_add_le (bdd_add hF hG) hn.1).trans
  apply (add_le_add (KWXprimeNorm295.NN_add_le hF hG) hn.2).trans
  change NN F+NN G+2*NN J ≤ _
  have hj := mul_le_mul_of_nonneg_left bJ (by norm_num : (0:ℝ)≤2)
  nlinarith only [bF,bG,hj]

end Input3OneSidedAction