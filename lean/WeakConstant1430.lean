import TestAntiderivative402
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace Input2WeakODE402

theorem integrable_test_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c : ℝ} {w : ℝ → F} (hw : LocallyIntegrableOn w (Set.Ioo a c))
    {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Set.Ioo a c) : Integrable (fun x => g x • w x) := by
  have hi := hw.integrableOn_compact_subset hgs hgc
  have hiw : Integrable ((tsupport g).indicator w) :=
    (integrable_indicator_iff (isClosed_tsupport g).measurableSet).2 hi
  have hp := hiw.smul_of_top_right (hg.memLp_top_of_hasCompactSupport hgc volume)
  convert hp using 1
  funext x
  by_cases hx : x ∈ tsupport g
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_not_mem hx, image_eq_zero_of_nmem_tsupport hx]

theorem exists_unit_test {a c : ℝ} (hac : a < c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioo a c ∧ ∫ b, ψ b = 1 := by
  let f : ContDiffBump ((a+c)/2) :=
    ⟨(c-a)/8, (c-a)/4, by linarith, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_, f.integral_normed⟩
  rw [f.tsupport_normed_eq (μ := volume), Real.closedBall_eq_Icc]
  intro x hx
  change (a+c)/2 - (c-a)/4 ≤ x ∧ x ≤ (a+c)/2 + (c-a)/4 at hx
  constructor <;> linarith [hx.1, hx.2]

theorem ae_const_of_weak_deriv_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a c : ℝ} (hac : a < c) (w : ℝ → F)
    (hw : LocallyIntegrableOn w (Set.Ioo a c))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a c →
      ∫ b, deriv φ b • w b = 0) :
    ∃ C : F, ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo a c → w b = C := by
  obtain ⟨ψ, hψ, hψc, hψs, hψ1⟩ := exists_unit_test hac
  let C : F := ∫ b, ψ b • w b
  have hiψ := integrable_test_smul hw hψ.continuous hψc hψs
  have hz : ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo a c → w b - C = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact hw.sub (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    · intro χ hχ hχc hχs
      obtain ⟨φ, hφ, hφc, hφs, hφd⟩ :=
        exists_test_antiderivative χ ψ hχ hχc hχs hψ hψc hψs hψ1
      have hiχ := integrable_test_smul hw hχ.continuous hχc hχs
      have heq : (∫ b, χ b • w b) - (∫ b, χ b) • C = 0 := by
        have hh := h φ hφ hφc hφs
        simp_rw [hφd, sub_smul, mul_smul] at hh
        have hi : Integrable (fun b => (∫ s, χ s) • (ψ b • w b)) := hiψ.smul _
        rw [integral_sub hiχ hi, integral_smul] at hh
        exact hh
      simp_rw [smul_sub]
      rw [integral_sub hiχ ((hχ.continuous.integrable_of_hasCompactSupport hχc).smul_const C),
        integral_smul_const]
      exact heq
  exact ⟨C, hz.mono fun b hb hbi => sub_eq_zero.mp (hb hbi)⟩
end Input2WeakODE402
