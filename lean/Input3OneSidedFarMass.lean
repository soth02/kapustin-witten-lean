import Input3OneSidedRatios
import Input3WeightedMovingPoint
import Input3FiniteImageAssembly
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWOneSided419
open Input3PhysicalKernel Input3Shell MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedFar

noncomputable def row (μ : ℝ) (ζ : ℝ → ℝ) (i : Fin 5) (p q : Point) : Input3Shell.Op :=
  factor μ p q • far ζ i p q

theorem row_measurable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (μ : ℝ) (i : Fin 5) (p : Point) :
    Measurable (row μ ζ i p) := (measurable_factor μ p).smul (Input3WeightedMotion.far_measurable hζ i p)

theorem scalar_first {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab →
    let F := fun q => factor μ p q*‖far ζ i p q‖
    Integrable F sourceMeasure ∧ (∫ q, F q ∂sourceMeasure) ≤ B := by
  obtain ⟨B,hB,H⟩ := Input3WeightedFar.first hm hm' hζ
  refine ⟨4*B,by positivity,?_⟩
  intro i p hp F
  let G := fun q => Input3WeightedFar.weight μ (p 3) (q 3)*‖far ζ i p q‖
  obtain ⟨hi,hb⟩ := H i p hp
  have hiG : Integrable (fun q => 4*G q) sourceMeasure := hi.const_mul 4
  have hF : Measurable F := (measurable_factor μ p).mul (Input3WeightedMotion.far_measurable hζ i p).norm
  have hh : ∀ᵐ q ∂sourceMeasure, 0≤F q ∧ F q≤4*G q := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    have hpos := div_pos (rS1_pos hq.2.1) (rS1_pos hp.1)
    exact ⟨mul_nonneg (Real.rpow_nonneg hpos.le _) (norm_nonneg _),
      (mul_le_mul_of_nonneg_right (ratio_le hm.le hm'.le hp.1 hq.2.1 hp.2.le hq.2.2.le) (norm_nonneg _)).trans_eq (by dsimp only [G]; ring)⟩
  have hiF : Integrable F sourceMeasure :=
    hiG.mono' hF.aestronglyMeasurable (hh.mono (fun q ⟨hn,hle⟩ => by rwa [Real.norm_eq_abs,abs_of_nonneg hn]))
  refine ⟨hiF,(integral_mono_ae hiF hiG (hh.mono (fun _ h => h.2))).trans ?_⟩
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem first {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab →
    Integrable (fun q => ‖row μ ζ i p q‖) sourceMeasure ∧
    (∫ q, ‖row μ ζ i p q‖ ∂sourceMeasure) ≤ B := by
  obtain ⟨B,hB,H⟩ := scalar_first hm hm' hζ
  refine ⟨B,hB,?_⟩
  intro i p hp
  obtain ⟨hi,hb⟩ := H i p hp
  have hh : ∀ᵐ q ∂sourceMeasure, ‖row μ ζ i p q‖ ≤ factor μ p q * ‖far ζ i p q‖ := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hq
    have hn : 0≤factor μ p q := Real.rpow_nonneg (div_pos (rS1_pos hq.2.1) (rS1_pos hp.1)).le _
    simpa only [row,Real.norm_eq_abs,abs_of_nonneg hn] using norm_smul_le (factor μ p q) (far ζ i p q)
  have hiF : Integrable (row μ ζ i p) sourceMeasure := hi.mono' (row_measurable hζ μ i p).aestronglyMeasurable hh
  exact ⟨hiF.norm,(integral_mono_ae hiF.norm hi hh).trans hb⟩

end Input3OneSidedFar