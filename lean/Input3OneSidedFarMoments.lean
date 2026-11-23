import Input3OneSidedFarMovement
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWOneSided419
open Input3PhysicalKernel Input3Shell MeasureTheory
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedFar

/-- Both far tests use the actual conjugated physical operator. The scale only sets
the radius and denominator for comparing two evaluation points. -/
def Tests (scale : ℝ → ℝ) (μ : ℝ) (ζ : ℝ → ℝ) (B : ℝ) : Prop :=
  0<B ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab →
    (Integrable (fun q => ‖row μ ζ i p q‖) sourceMeasure ∧
       (∫ q, ‖row μ ζ i p q‖ ∂sourceMeasure) ≤ B) ∧
    ∀ (p' : Point), p'∈KWMW272.Slab → 0<rT p p' → rT p p'≤scale (p 3)/1024 →
       Integrable (fun q => ‖row μ ζ i p q-row μ ζ i p' q‖) sourceMeasure ∧
       (∫ q, ‖row μ ζ i p q-row μ ζ i p' q‖ ∂sourceMeasure) ≤ B*(rT p p'/scale (p 3))^(1/3:ℝ)

/-- The full height-four slab, with the original period-six source integral. -/
theorem moments {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, Tests id μ ζ B := by
  obtain ⟨A,hA,HA⟩ := first hm hm' hζ
  obtain ⟨D,_,HD⟩ := moving_small hm hm' hζ
  let t := (1/2048:ℝ)^(1/3:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos (by norm_num) _
  let B := max A (max D (2*A/t))
  have hBA : A≤B := le_max_left .. 
  have hBD : D≤B := (le_max_left ..).trans (le_max_right ..)
  have hBC : 2*A/t≤B := (le_max_right ..).trans (le_max_right ..)
  have hB : 0<B := hA.trans_le hBA
  refine ⟨B,hB,?_⟩
  intro i p hp
  obtain ⟨hi,hb⟩ := HA i p hp
  refine ⟨⟨hi,hb.trans hBA⟩,?_⟩
  intro p' hp' hδ _
  let d := rT p p'/p 3
  have hd : 0<d := div_pos hδ hp.1
  change _ ∧ _ ≤ B*d^(1/3:ℝ)
  by_cases hc : rT p p'≤p 3/2048
  · obtain ⟨hI,H⟩ := HD i p p' hp hp' hδ hc
    exact ⟨hI,H.trans (mul_le_mul_of_nonneg_right hBD (Real.rpow_nonneg hd.le _))⟩
  obtain ⟨hi',hb'⟩ := HA i p' hp'
  let F := fun q => ‖row μ ζ i p q-row μ ζ i p' q‖
  let G := fun q => ‖row μ ζ i p q‖+‖row μ ζ i p' q‖
  have H (q : Point) : F q≤G q := norm_sub_le .. 
  have hG : Integrable G sourceMeasure := hi.add hi'
  have hF : Integrable F sourceMeasure := hG.mono'
    ((row_measurable hζ μ i p).sub (row_measurable hζ μ i p')).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤F q from norm_nonneg _)] using H q)
  have hsum := integral_mono hF hG H
  dsimp only [G] at hsum
  rw [integral_add hi hi'] at hsum
  have ht' : t≤d^(1/3:ℝ) := Real.rpow_le_rpow (by norm_num : 0≤(1/2048:ℝ))
    ((le_div_iff₀ hp.1).mpr (by linarith [lt_of_not_ge hc])) (by norm_num)
  refine ⟨hF,hsum.trans ?_⟩
  calc
    _ ≤ 2*A := by linarith only [hb,hb']
    _ ≤ B*t := (div_le_iff₀ ht).mp hBC
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' hB.le

/-- The same original rows satisfy the tests at the 419 defining-function scale. -/
theorem defining_scale_moments {μ : ℝ} (hm : -1<μ) (hm' : μ<1)
    {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ B : ℝ, Tests rS1 μ ζ B := by
  obtain ⟨B,hB,H⟩ := moments hm hm' hζ
  refine ⟨B,hB,?_⟩
  intro i p hp
  refine ⟨(H i p hp).1,?_⟩
  intro p' hp' hδ hc
  have hab := (radius_bounds hp.1 hp.2.le).2
  obtain ⟨hi,hb⟩ := (H i p hp).2 p' hp' hδ (by change rT p p'≤p 3/1024;linarith)
  refine ⟨hi,hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos hδ hp.1).le ?_ (by norm_num)) hB.le)⟩
  exact div_le_div_of_nonneg_left hδ.le (rS1_pos hp.1) hab

end Input3OneSidedFar