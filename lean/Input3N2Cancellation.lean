import Input3N2Tangential
import Input3N2Normal
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
namespace Input3N2

private noncomputable def left (L : Input3Shell.Op) : Input3Shell.Op →L[ℝ] Input3Shell.Op :=
  ContinuousLinearMap.compL ℝ KWFmu370.St KWFmu370.St KWFmu370.St L

/-- An explicit row-independent cancellation constant in the original real fibre operator norm. -/
noncomputable def constant (A : ℝ) : ℝ := A + 224*A +
  (‖opA‖*A + (‖opJ 0‖+‖opJ 1‖+‖opJ 2‖)*(224*A))

theorem normal_integral {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : p ∈ KWMW272.Slab) (e : ℝ) (he : 0 < e) {C : Set ℝ} (hC : MeasurableSet C) :
    let I (i : Fin 5) := ∫ q in hard p e C, near ζ i p q ∂sourceMeasure
    I 4 = opA.comp (I 0) - ((opJ 0).comp (I 1) + (opJ 1).comp (I 2) + (opJ 2).comp (I 3)) := by
  let μ := sourceMeasure.restrict (hard p e C)
  let g (i : Fin 5) := near ζ i p
  have hi (i : Fin 5) : Integrable (g i) μ := hard_integrable hζ hA p hp.1 i e he hC
  have hg (L : Input3Shell.Op) (i : Fin 5) : Integrable (fun q => left L (g i q)) μ :=
    (left L).integrable_comp (hi i)
  have h := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall (fun q => normal_kernel ζ p q))
  change (∫ q, g 4 q ∂μ) = ∫ q, left opA (g 0 q) - (left (opJ 0) (g 1 q) + left (opJ 1) (g 2 q) + left (opJ 2) (g 3 q)) ∂μ at h
  have hab : Integrable (fun q => left (opJ 0) (g 1 q) + left (opJ 1) (g 2 q)) μ := (hg _ _).add (hg _ _)
  have habc : Integrable (fun q => left (opJ 0) (g 1 q) + left (opJ 1) (g 2 q) + left (opJ 2) (g 3 q)) μ := hab.add (hg _ _)
  rw [integral_sub (hg opA 0) habc,
    integral_add hab (hg (opJ 2) 3),integral_add (hg (opJ 0) 1) (hg (opJ 1) 2),
    (left opA).integral_comp_comm (hi 0),(left (opJ 0)).integral_comp_comm (hi 1),
    (left (opJ 1)).integral_comp_comm (hi 2),(left (opJ 2)).integral_comp_comm (hi 3)] at h
  exact h

theorem all_clips {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : p ∈ KWMW272.Slab) (e : ℝ) (he : 0 < e) {C : Set ℝ} (hC : MeasurableSet C) (i : Fin 5) :
    IntegrableOn (near ζ i p) (hard p e C) sourceMeasure ∧
    ‖∫ q in hard p e C, near ζ i p q ∂sourceMeasure‖ ≤ constant A := by
  let I (j : Fin 5) := ∫ q in hard p e C, near ζ j p q ∂sourceMeasure
  have h₀ : ‖I 0‖ ≤ A := value_hard hζ hA p hp.1 e he hC
  have h₁ : ‖I 1‖ ≤ 224*A := tangent_hard hζ hA p hp 0 e he hC
  have h₂ : ‖I 2‖ ≤ 224*A := tangent_hard hζ hA p hp 1 e he hC
  have h₃ : ‖I 3‖ ≤ 224*A := tangent_hard hζ hA p hp 2 e he hC
  have hnn : 0 ≤ ‖opA‖*A + (‖opJ 0‖+‖opJ 1‖+‖opJ 2‖)*(224*A) := by
    have ha := hA.1; positivity
  have ha : A ≤ constant A := by unfold constant; linarith [hA.1]
  have ht : 224*A ≤ constant A := by unfold constant; linarith [hA.1]
  refine ⟨hard_integrable hζ hA p hp.1 _ e he hC,?_⟩
  change ‖I i‖ ≤ _
  fin_cases i
  · exact h₀.trans ha
  · exact h₁.trans ht
  · exact h₂.trans ht
  · exact h₃.trans ht
  · have h := normal_integral hζ hA p hp e he hC
    change I 4 = opA.comp (I 0) - ((opJ 0).comp (I 1) + (opJ 1).comp (I 2) + (opJ 2).comp (I 3)) at h
    change ‖I 4‖ ≤ constant A
    rw [h]
    have bnd (L V : Input3Shell.Op) {B : ℝ} (hv : ‖V‖ ≤ B) : ‖L.comp V‖ ≤ ‖L‖*B :=
      (L.opNorm_comp_le V).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    refine (norm_sub_le _ _).trans ((add_le_add (bnd opA _ h₀) ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (bnd _ _ h₁) (bnd _ _ h₂))) (bnd _ _ h₃)))).trans ?_)
    unfold constant
    linarith [hA.1]

/-- Written 328 at the literal 920/330 consumer. The value and derivative sizes are the only
external bound. Actual translation, off-diagonal differentiation, the five-row residual,
endpoint clipping and absence of a support factor are proved in the application. -/
theorem cancellation {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A) :
    NearCancellation ζ (constant A) := by
  constructor
  · unfold constant
    have ha := hA.1; positivity
  intro i p hp e he
  constructor
  · intro η _ _
    have H := (all_clips hζ hA p hp e he (C := Ioo η (4-η)) measurableSet_Ioo i).2
    have h : hard p e (Ioo η (4-η)) = {q : Point | e*p 3 < rT p q ∧ η < q 3 ∧ q 3 < 4-η} := by
      ext q
      simp only [hard,mem_setOf_eq,mem_Ioo,lt_div_iff₀ hp.1]
    rwa [h] at H
  · have H := (all_clips hζ hA p hp e he (C := univ) MeasurableSet.univ i).2
    have h : hard p e univ = {q : Point | e*p 3 < rT p q} := by
      ext q
      simp only [hard,mem_setOf_eq,mem_univ,and_true,lt_div_iff₀ hp.1]
    rwa [h] at H

end Input3N2
