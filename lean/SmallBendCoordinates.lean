import BentInverse
import BentSmoothness
import BentSupport
import CompactFamilySmallness
import MinimumTarget

/-! Nonzero-bend coordinate inversion from actual ValidData. One amplitude
threshold works at every spatial point and at every height of the alignment.
No scalar background or supplied Lipschitz bound is used. This proves global
bijectivity and forward smoothness, not yet full ValidGeometry: inverse
smoothness, positive determinant and the Gram--Schmidt norms remain separate. -/
noncomputable section
namespace KWTargetSmallBendCoordinates
open KWTargetApproximation KWMinimumTarget KWTargetBentInverse
open scoped ContDiff NNReal

private theorem norm_le_amplitudeSize (s : Amplitude) : ‖s‖ ≤ amplitudeSize s := by
  apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
  intro j
  fin_cases j <;> simp only [Real.norm_eq_abs,amplitudeSize]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- Both the collar displacement and every actual height-scaled displacement
have contraction constant at most 1/2 below one common amplitude threshold. -/
theorem small_displacements (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      LipschitzWith (1/2) (displacement d s) ∧
      ∀ y : ℝ, LipschitzWith (1/2) (displacement d ((d.heightCutoff y) • s)) := by
  have hj : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry (displacement d)) :=
    (KWTargetBentSmoothness.joint_psi_smooth d hd).sub contDiff_snd
  have hz (q : BoundaryPoint) : displacement d 0 q=0 := by
    simp [displacement,psi_zero]
  obtain ⟨rho,hrho,hsmall⟩ := KWCompactFamilySmallness.lipschitz_half_small
    (displacement d) hz hj (KWTargetBentSupport.uniform_compact_support d hd)
  refine ⟨rho,hrho,?_⟩
  intro s hs
  have hn : ‖s‖ < rho := lt_of_le_of_lt (norm_le_amplitudeSize s) hs
  refine ⟨hsmall s hn,?_⟩
  intro y
  apply hsmall
  have hh := hd.2.2.2.2.2.2.2.2.2.2 y
  have hn' : ‖(d.heightCutoff y) • s‖ ≤ ‖s‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1]
    nlinarith [norm_nonneg s,hh.2.1]
  exact lt_of_le_of_lt hn' hn

/-- Actual global coordinate maps, for every sufficiently small nonzero bend
as well as zero. Their explicit inverses are the convergent constructions in
BentInverse, with fixed-point and geometric-error theorems already proved. -/
theorem small_bend_coordinates (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      Function.Bijective (collarMap d s) ∧ Function.Bijective (alignment d s) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (collarMap d s) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (alignment d s) := by
  obtain ⟨rho,hrho,hsmall⟩ := small_displacements d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs
  obtain ⟨hcollar,halign⟩ := hsmall s hs
  have hhalf : (1/2 : ℝ≥0) < 1 := by apply NNReal.coe_lt_coe.mp; norm_num
  have hc := collar_inverse d s (1/2) hhalf hcollar
  have ha := alignment_inverse d s (1/2) hhalf halign
  exact ⟨⟨hc.1.injective,hc.2.1.surjective⟩,
    ⟨ha.1.injective,ha.2.1.surjective⟩,
    KWTargetBentSmoothness.collar_smooth d hd s,
    KWTargetBentSmoothness.alignment_smooth d hd s⟩

end KWTargetSmallBendCoordinates
