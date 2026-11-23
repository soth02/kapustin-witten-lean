import Input3OneSidedNearOnFields
import Input3OneSidedFarCentered
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWOneSided419 KWFprime255
open Input3PhysicalKernel Input3Shell Input3SourceCutoffs MWLitLprimeCLM775 MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

noncomputable def weight (μ : ℝ) (p : Point) := (rS1 (p 3))^μ
noncomputable def weightedField (μ : ℝ) (H : Point → KWFmu370.St) (p : Point) := weight μ p • H p

theorem weight_pos (μ : ℝ) {p : Point} (hp : p∈KWMW272.Slab) : 0<weight μ p :=
  Real.rpow_pos_of_pos (rS1_pos hp.1) _

theorem mul_factor (μ : ℝ) {p q : Point} (hp : p∈KWMW272.Slab) (hq : q∈KWMW272.Slab) :
    weight μ p*Input3OneSidedFar.factor μ p q=weight μ q := by
  unfold Input3OneSidedFar.factor weight
  rw [Real.div_rpow (rS1_pos hq.1).le (rS1_pos hp.1).le]
  field_simp [(Real.rpow_pos_of_pos (rS1_pos hp.1) μ).ne']

theorem source_identity (μ : ℝ) (ζ : ℝ → ℝ) (i : Fin 5) (H : Point → KWFmu370.St)
    {p q : Point} (hp : p∈KWMW272.Slab) (hq : q∈KWMW272.Slab) :
    psi i (weightedField μ H) p q = weight μ p •
      (centered (near ζ i) μ H p q + centered (far ζ i) μ H p q) := by
  let a := Input3OneSidedFar.factor μ p q • H q-H p
  have h : centered (near ζ i) μ H p q+centered (far ζ i) μ H p q=physical i p q a := by
    change ζ _ • physical i p q a + (1-ζ _) • physical i p q a=_
    rw [←add_smul,add_sub_cancel,one_smul]
  rw [h,←map_smul (physical i p q)]
  unfold psi weightedField
  congr 1
  dsimp only [a]
  rw [smul_sub,smul_smul,mul_factor μ hp hq]

/-- Integrability for the actual weighted 920 physical source, even when the raw
input grows at the lower end. -/
theorem original_integrable {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ}
    (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hPer : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p : Point} (hp : p∈KWMW268.Q0box 0) :
    Integrable (psi i (weightedField μ H) p) sourceMeasure := by
  have hN := near_integrable (μ:=μ) hζ i hc hPer hb hp
  have hF := (centered_far hm hm' hζ i hc hPer hb hp).1
  apply ((hN.add hF).smul (weight μ p)).congr
  filter_upwards [Input3FiniteDimg.ae_cell] with q hq
  exact (source_identity μ ζ i H hp.2 hq.2).symm

theorem original_split {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ}
    (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hPer : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p : Point} (hp : p∈KWMW268.Q0box 0) :
    (weight μ p)⁻¹ • action i (weightedField μ H) p =
      mass i p (H p)+centeredPart (near ζ i) μ H p+centeredPart (far ζ i) μ H p := by
  have hN := near_integrable (μ:=μ) hζ i hc hPer hb hp
  have hF := (centered_far hm hm' hζ i hc hPer hb hp).1
  have eq : psi i (weightedField μ H) p =ᵐ[sourceMeasure] (fun q => weight μ p •
      (centered (near ζ i) μ H p q + centered (far ζ i) μ H p q)) := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    exact source_identity μ ζ i H hp.2 hq.2
  unfold action centeredPart
  rw [integral_congr_ae eq,integral_smul,integral_add hN hF,weightedField,map_smul,←smul_add,smul_smul,
    inv_mul_cancel₀ (weight_pos μ hp.2).ne',one_smul,add_assoc]

/-- The original physical five-row action is bounded on sources with the 419 one-sided
weight. The chart norm uses every height in the original height-four period cell. -/
theorem c5 {μ : ℝ} (hm : -1<μ) (hm' : μ<1) : ∃ C : ℝ, 0<C ∧
    ∀ (i : Fin 5) (H : Point → KWFmu370.St), ContinuousOn H KWMW272.Slab →
    KWGraph545.PeriodicInterior 0 H → ChartBdd H →
    let F := fun p => (weight μ p)⁻¹ • action i (weightedField μ H) p
    ChartBdd F ∧ NN F≤C*NN H := by
  let ζ := zeta1197
  have hζ : ZetaAdmSmooth1197 ζ := zeta1197_admissible
  obtain ⟨N,hN,HN⟩ := near_centered_norm hm.le hm'.le hζ
  obtain ⟨D,hD,HD⟩ := far_centered_norm hm hm' hζ
  have hS := MWLitSpectralMassBounds155.sspecOf_nonneg MWLitFibreSpectralProjectors149.E149
  have hS' : 0≤Sspec := hS
  refine ⟨4*Sspec+N+D,by positivity,?_⟩
  intro i H hc hPer hb F
  let M := fun p => mass i p (H p)
  let A := centeredPart (near ζ i) μ H
  let B := centeredPart (far ζ i) μ H
  have he : EqOn F (M+A+B) (KWMW268.Q0box 0) := fun _ hp => original_split hm hm' hζ i hc hPer hb hp
  obtain ⟨hM,bM⟩ := mass_norm i H hb
  obtain ⟨hA,bA⟩ := HN i H hc hPer hb
  obtain ⟨hB,bB⟩ := HD i H hc hPer hb
  have hsum := bdd_add (bdd_add hM hA) hB
  refine ⟨bdd_of_rho (bounds hsum).1 (KWXprimeU1.RhoBound_congr he.symm (bounds hsum).2),?_⟩
  rw [NN_congr he]
  apply (KWXprimeNorm295.NN_add_le (bdd_add hM hA) hB).trans
  apply (add_le_add (KWXprimeNorm295.NN_add_le hM hA) bB).trans
  exact (add_le_add_right (add_le_add bM bA) _).trans_eq (by ring)

end Input3OneSidedAction