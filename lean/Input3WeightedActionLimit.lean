import Input3OneSidedOriginalAction
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWOneSided419 KWFprime255
open Input3PhysicalKernel Input3Shell Input3SourceCutoffs Input3OneSidedAction MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

/-- All five original physical actions commute with bounded pointwise convergence of
the 419-normalized data, including the source diagonal and both height ends. -/
theorem action_limit {μ : ℝ} (hm : -1<μ) (hm' : μ<1) (i : Fin 5)
    (F : ℕ → Point → KWFmu370.St) (H : Point → KWFmu370.St)
    (hc : ∀ n, ContinuousOn (F n) KWMW272.Slab) (hPer : ∀ n, KWGraph545.PeriodicInterior 0 (F n))
    (hb : ∀ n, ChartBdd (F n)) {M : ℝ} (hM : ∀ n, NN (F n)≤M)
    (hlim : ∀ q∈KWMW268.Q0box 0, Tendsto (fun n => F n q) atTop (nhds (H q)))
    {p : Point} (hp : p∈KWMW268.Q0box 0) :
    Tendsto (fun n => action i (weightedField μ (F n)) p) atTop (nhds (action i (weightedField μ H) p)) := by
  let ζ := zeta1197
  have hζ : ZetaAdmSmooth1197 ζ := zeta1197_admissible
  obtain ⟨D,hD,hFreeze⟩ := freeze_norm μ
  obtain ⟨A,hA⟩ := Input3NearSlope.complete hζ
  have hA0 := hA.1
  have M0 := (bounds (hb 0)).1.trans (hM 0)
  let S := shellWeight p (-4+1/3) (1/32)
  let K := Input3OneSidedFar.row μ ζ i p
  let B := far ζ i p
  let J := fun q => (2*A*D*M)*S q + ‖K q‖*M + ‖B q‖*M
  have hS : Integrable S sourceMeasure := by
    change Integrable (annularWeight p (-4+1/3) 0 (1/32)) sourceMeasure
    rw [weight_profile p hp.2.1]
    exact (Input3NearVolume.near p hp.2.1 (1/32) (by norm_num) (by norm_num)).1
  obtain ⟨_,_,hK⟩ := Input3OneSidedFar.first hm hm' hζ
  obtain ⟨_,_,hB⟩ := Input3EntireFarMoments.far_moments hζ
  have hJ : Integrable J sourceMeasure :=
    ((hS.const_mul _).add (((hK i p hp.2).1).mul_const M)).add (((hB i p hp.2).1.1).mul_const M)
  have hn (q : Point) : 0≤S q := indicator_nonneg
    (fun x h => mul_nonneg (Real.rpow_nonneg hp.2.1.le _) (Real.rpow_nonneg (show 0≤x from h.1.le) _)) _
  have hnF (n : ℕ) (q : Point) (hq : q∈KWMW268.Q0box 0) : ‖F n q‖ ≤ M :=
    ((bounds (hb n)).2.1 q hq).trans (hM n)
  have dom (n : ℕ) : ∀ᵐ q ∂sourceMeasure, ‖psi i (weightedField μ (F n)) p q‖≤weight μ p * J q := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    have hfb := hFreeze _ hp.2.1 hp.2.2.le _ (hb n)
    have HN := near_increment_bound hζ hA i (freeze_cont hp.2.1 (hc n)) (freeze_periodic (hPer n)) hfb.1 hp hq
    have hn' : ‖centered (near ζ i) μ (F n) p q‖ ≤ (2*A*D*M)*S q := by
      rw [near_frozen hζ i (F n) hp.2 hp.2 (by rw [sub_self,abs_zero];linarith [hp.2.1]) hq.2,factor_self μ hp.2,one_smul]
      apply HN.trans
      apply mul_le_mul_of_nonneg_right _ (hn q)
      exact (mul_le_mul_of_nonneg_left (hfb.2.trans (mul_le_mul_of_nonneg_left (hM n) hD.le)) (by positivity : 0≤2*A)).trans_eq (by ring)
    have hf' : ‖centered (far ζ i) μ (F n) p q‖ ≤ ‖K q‖*M+‖B q‖*M := by
      have e : centered (far ζ i) μ (F n) p q = K q (F n q)-B q (F n p) := by
        simp only [centered,K,B,Input3OneSidedFar.row,ContinuousLinearMap.smul_apply,map_sub,map_smul]
      rw [e]
      exact (norm_sub_le ..).trans (add_le_add
        (((K q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnF n q hq) (norm_nonneg _)))
        (((B q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnF n p hp) (norm_nonneg _))))
    rw [source_identity μ ζ i (F n) hp.2 hq.2,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos μ hp.2)]
    apply mul_le_mul_of_nonneg_left _ (weight_pos μ hp.2).le
    exact ((norm_add_le ..).trans (add_le_add hn' hf')).trans_eq (by dsimp only [J]; ring)
  have hPt {q : Point} (hq : q∈KWMW268.Q0box 0) :
      Tendsto (fun n => weightedField μ (F n) q) atTop (nhds (weightedField μ H q)) :=
    tendsto_const_nhds.smul (hlim q hq)
  have hlim' : ∀ᵐ q ∂sourceMeasure, Tendsto (fun n => psi i (weightedField μ (F n)) p q) atTop (nhds (psi i (weightedField μ H) p q)) := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    exact (physical i p q).continuous.continuousAt.tendsto.comp ((hPt hq).sub (hPt hp))
  have hInt := tendsto_integral_of_dominated_convergence (fun q => weight μ p*J q)
    (fun n => (original_integrable hm hm' hζ i (hc n) (hPer n) (hb n) hp).aestronglyMeasurable)
    (hJ.const_mul _) dom hlim'
  exact ((mass i p).continuous.continuousAt.tendsto.comp (hPt hp)).add hInt

end Input3OneSidedRaw