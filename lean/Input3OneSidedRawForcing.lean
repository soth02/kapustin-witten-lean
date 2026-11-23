import Input3OneSidedOriginalAction
open MWLitCpackElaboration1201 KWTargetPerturbation KWOneSided419 KWFprime255
open Input3PhysicalKernel Input3Shell Input3SourceCutoffs Input3OneSidedAction
open MWLitLprimeCLM775 MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

noncomputable def normalized (μ : ℝ) (f : Point → KWFmu370.St) (p : Point) := (weight μ p)⁻¹ • (p 3 • f p)

/-- This formula uses the original packing and the original physical action; its definition
is shared by every weight. -/
noncomputable def rawRow (i : Fin 5) (f : Point → KWFmu370.St) (p : Point) :=
  action i (Input3ImageData.weighted f) p

theorem represents (μ : ℝ) (f : Point → KWFmu370.St) :
    EqOn (weightedField μ (fun q => Cpack1201 (normalized μ f q))) (Input3ImageData.weighted f) KWMW272.Slab := by
  intro p hp
  unfold weightedField normalized Input3ImageData.weighted
  change weight μ p • Cpack1201 ((weight μ p)⁻¹ • (p 3 • f p))=Cpack1201 (p 3 • f p)
  rw [map_smul Cpack1201,smul_inv_smul₀ (weight_pos μ hp).ne']

theorem action_congr {f g : Point → KWFmu370.St} (h : EqOn f g KWMW272.Slab) (i : Fin 5) {p : Point}
    (hp : p∈KWMW272.Slab) : action i f p=action i g p := by
  unfold action
  rw [h hp]
  congr 1
  apply integral_congr_ae
  filter_upwards [Input3FiniteDimg.ae_cell] with q hq
  simp only [psi,h hq.2,h hp]

theorem raw_c5 {μ : ℝ} (hm : -1<μ) (hm' : μ<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ (i : Fin 5) (f : Point → KWFmu370.St),
      ContinuousOn (normalized μ f) KWMW272.Slab → KWGraph545.PeriodicInterior 0 (normalized μ f) →
      ChartBdd (normalized μ f) →
      (∀ p∈KWMW268.Q0box 0, Integrable (psi i (Input3ImageData.weighted f) p) sourceMeasure) ∧
      ChartBdd (fun p => (weight μ p)⁻¹ • rawRow i f p) ∧
      NN (fun p => (weight μ p)⁻¹ • rawRow i f p) ≤ C * NN (normalized μ f) := by
  obtain ⟨B,hB,HB⟩ := c5 hm hm'
  refine ⟨B*‖Cpack1201‖,mul_nonneg hB.le (norm_nonneg _),?_⟩
  intro i f hc hPer hb
  let H := fun p => Cpack1201 (normalized μ f p)
  have hH : ContinuousOn H KWMW272.Slab := Cpack1201.continuous.comp_continuousOn hc
  have hP : KWGraph545.PeriodicInterior 0 H := fun p hp j => congrArg Cpack1201 (hPer p hp j)
  have hh : ChartBdd H := bdd_of_rho (mul_nonneg (norm_nonneg _) (bounds hb).1) (rho_clm Cpack1201 (bounds hb).2)
  obtain ⟨hF,bF⟩ := HB i H hH hP hh
  have he : EqOn (fun p => (weight μ p)⁻¹ • rawRow i f p) (fun p => (weight μ p)⁻¹ • action i (weightedField μ H) p)
      (KWMW268.Q0box 0) := fun p hp => congrArg ((weight μ p)⁻¹ • ·) (action_congr (represents μ f).symm i hp.2)
  refine ⟨?_,bdd_of_rho (bounds hF).1 (KWXprimeU1.RhoBound_congr he.symm (bounds hF).2),?_⟩
  · intro p hp
    apply (original_integrable hm hm' MWLitSmoothCutoffAdmissibility1197.zeta1197_admissible i hH hP hh hp).congr
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    simp only [psi,(represents μ f) hp.2,(represents μ f) hq.2,H]
  · rw [NN_congr he]
    exact (bF.trans (mul_le_mul_of_nonneg_left (NN_clm_le Cpack1201 hb) hB.le)).trans_eq (by ring)

end Input3OneSidedRaw