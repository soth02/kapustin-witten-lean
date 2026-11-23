import Input3ChartActionBounds

open MeasureTheory Set Filter KWTargetPerturbation KWFprime255 Input3PhysicalKernel Input3SourceCutoffs
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

def near (ζ : ℝ → ℝ) (i : Fin 5) (p q : Point) :=
  ζ (rT p q / p 3) • physical i p q
def far (ζ : ℝ → ℝ) (i : Fin 5) (p q : Point) :=
  (1 - ζ (rT p q / p 3)) • physical i p q
abbrev Op := KWFmu370.St →L[ℝ] KWFmu370.St
noncomputable def applyKernel (K : Point → Point → Op) (H : Point → KWFmu370.St) (p q : Point) :=
  K p q (H q - H p)
def part (K : Point → Point → Op) (H : Point → KWFmu370.St) (p : Point) :=
  ∫ q, applyKernel K H p q ∂sourceMeasure

theorem split_integrable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5)
    (H : Point → KWFmu370.St) (hc : ContinuousOn H KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 H)
    (hb : ChartBdd H) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    Integrable (applyKernel (near ζ i) H p) sourceMeasure ∧
    Integrable (applyKernel (far ζ i) H p) sourceMeasure ∧
    action i H p = mass i p (H p) + part (near ζ i) H p + part (far ζ i) H p := by
  obtain ⟨hN,hR⟩ := bounds hb
  have hi := Input3GlobalSource.psi_integrable i H hc hP hN hR hp
  let z := fun q => ζ (rT p q / p 3)
  have hz : Measurable z := hζ.1.continuous.measurable.comp ((measurable_radius p).div_const _)
  have dominate (a : Point → ℝ) (ha : Measurable a) (hb' : ∀ q, |a q| ≤ 1) :
      Integrable (fun q => a q • psi i H p q) sourceMeasure := by
    apply hi.norm.mono' (ha.aestronglyMeasurable.smul hi.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb' q)
  have hn : Integrable (applyKernel (near ζ i) H p) sourceMeasure :=
    dominate z hz (fun q => (abs_of_nonneg (hζ.2.1 _).1) ▸ (hζ.2.1 _).2)
  have hf : Integrable (applyKernel (far ζ i) H p) sourceMeasure := by
    apply dominate (fun q => 1-z q) (measurable_const.sub hz)
    intro q
    have b := hζ.2.1 (rT p q/p 3)
    change |1-ζ (rT p q/p 3)| ≤ 1
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨hn,hf,?_⟩
  rw [action,part,part,add_assoc,← integral_add hn hf]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change psi i H p q = z q • psi i H p q + (1-z q) • psi i H p q
    rw [← add_smul,add_sub_cancel,one_smul]

/-- The far moments of 920 on its stated slab, including motion of both cutoffs. -/
def FarMoments (ζ : ℝ → ℝ) (B : ℝ) : Prop := 0 ≤ B ∧
  ∀ (j : Fin 5) (p : Point), p ∈ KWMW272.Slab →
    (Integrable (fun q => ‖far ζ j p q‖) sourceMeasure ∧ (∫ q, ‖far ζ j p q‖ ∂sourceMeasure) ≤ B) ∧
    ∀ p' ∈ KWMW272.Slab, 0 < rT p p' → rT p p' ≤ (1/1024) * p 3 →
      Integrable (fun q => ‖far ζ j p q - far ζ j p' q‖) sourceMeasure ∧
      (∫ q, ‖far ζ j p q - far ζ j p' q‖ ∂sourceMeasure) ≤ B * (rT p p' / p 3) ^ (1/3:ℝ)

end Input3Shell
