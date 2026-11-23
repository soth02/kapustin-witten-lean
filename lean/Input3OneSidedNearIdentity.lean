import Input3FrozenChartFields
import Input3OneSidedFarOnFields
import Input3NearActionNorm
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWOneSided419
open Input3PhysicalKernel Input3Shell MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

noncomputable def centered (K : Point → Point → Input3Shell.Op) (μ : ℝ) (H : Point → KWFmu370.St)
    (p q : Point) := K p q (Input3OneSidedFar.factor μ p q • H q-H p)

noncomputable def centeredPart (K : Point → Point → Input3Shell.Op) (μ : ℝ) (H : Point → KWFmu370.St)
    (p : Point) := ∫ q, centered K μ H p q ∂sourceMeasure

theorem factor_self (μ : ℝ) {p : Point} (hp : p∈KWMW272.Slab) : Input3OneSidedFar.factor μ p p=1 := by
  unfold Input3OneSidedFar.factor;rw [div_self (rS1_pos hp.1).ne',Real.one_rpow]

theorem near_frozen {μ : ℝ} {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5)
    (H : Point → KWFmu370.St) {p P : Point} (hp : p∈KWMW272.Slab) (hP : P∈KWMW272.Slab)
    (hc : |P 3-p 3|≤p 3/8) {q : Point} (hq : q∈KWMW272.Slab) :
    centered (near ζ i) μ H P q = Input3OneSidedFar.factor μ P p •
      applyKernel (near ζ i) (freeze μ (p 3) H) P q := by
  let K := near ζ i P q
  by_cases hz : K=0
  · change K _ = _ • K _
    rw [hz]; simp
  have hn := (near_support hζ i P q hz).2
  have hrad := (radius_coords P q).2
  have hnear := (div_lt_iff₀ hP.1).mp hn
  have hdis := abs_le.mp hc
  have hdis' := abs_le.mp hrad
  have he {x : Point} (hl : p 3/2≤x 3) (hu : x 3≤2*p 3) :
      freeze μ (p 3) H x = Input3OneSidedFar.factor μ p x • H x := by
    simp only [freeze,frozen,clip_fix hl hu,Input3OneSidedFar.factor]
  have heP := he (x:=P) (by linarith [hdis.1,hp.1]) (by linarith [hdis.2,hp.1])
  have heq := he (x:=q) (by linarith [hdis.1,hdis'.2,hp.1]) (by linarith [hdis.2,hdis'.1,hp.1])
  have hrec : Input3OneSidedFar.factor μ P p * Input3OneSidedFar.factor μ p P=1 :=
    (Input3OneSidedFar.factor_mul μ hP hp hP).symm.trans (factor_self μ hP)
  unfold centered applyKernel
  rw [heP,heq,←map_smul (near ζ i P q),smul_sub,smul_smul,smul_smul,hrec,one_smul,←Input3OneSidedFar.factor_mul μ hP hp hq]

theorem near_part_frozen {μ : ℝ} {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5)
    (H : Point → KWFmu370.St) {p P : Point} (hp : p∈KWMW272.Slab) (hP : P∈KWMW272.Slab)
    (hc : |P 3-p 3|≤p 3/8) :
    centeredPart (near ζ i) μ H P = Input3OneSidedFar.factor μ P p • part (near ζ i) (freeze μ (p 3) H) P := by
  unfold centeredPart part
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards [Input3FiniteDimg.ae_cell] with q hq
  exact near_frozen hζ i H hp hP hc hq.2

theorem near_integrable {μ : ℝ} {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5)
    {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hPer : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p : Point} (hp : p∈KWMW268.Q0box 0) :
    Integrable (centered (near ζ i) μ H p) sourceMeasure := by
  obtain ⟨_,_,hNorm⟩ := freeze_norm μ
  have hf := (hNorm _ hp.2.1 hp.2.2.le _ hb).1
  have hi := (split_integrable hζ i _ (freeze_cont hp.2.1 hc) (freeze_periodic hPer) hf hp).1
  apply hi.congr
  filter_upwards [Input3FiniteDimg.ae_cell] with q hq
  simpa only [factor_self μ hp.2,one_smul] using
    (near_frozen (μ:=μ) hζ i H hp.2 hp.2 (by rw [sub_self,abs_zero];linarith [hp.2.1]) hq.2).symm

end Input3OneSidedAction