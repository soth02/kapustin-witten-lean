import HolderFieldEncoding
import HolderCutoffSource
import KernelConvolutionHolder

/-! The actual compact-field estimate sums all eight principal-source rows
and recovers every connection/Higgs coefficient. No source regularity input
is added: it follows from the supplied smooth compact field. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWHolderCompactEstimate
open KWTargetPerturbation KWA1Operator KWDiracKernel KWHolderFieldEncoding
open KWHolderCutoffLocalization KWHolderCutoffSource KWKernelConvolutionHolder
open KWHolderCutoffGeometry KWA3HeightForcingLp KWA3LinearHolder
open MeasureTheory Set
open scoped ContDiff

def compactHolderConstant : ℝ := 8 * (1088 * (20736 + 20736)) / kernelMass

theorem compact_holder_constant_positive : 0 < compactHolderConstant :=
  div_pos (by norm_num) kernel_mass_positive

theorem compact_component_difference (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U))
    (hc : HasCompactSupport (correctionValue U)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y, ‖physicalLinear 0 U y‖ ≤ M) (x x' : Point)
    (hw : ∀ y, physicalLinear 0 U y ≠ 0 → ‖x-y‖ ≤ 1 ∧ ‖x'-y‖ ≤ 1)
    (r : Fin 8) (k : Fin 3) :
    |rowEncoding U r k x-rowEncoding U r k x'| ≤
      compactHolderConstant * M * ‖x-x'‖ ^ (1/3 : ℝ) := by
  have hd := principal_source_smooth U hU
  have hs := principal_source_compact U hU hc
  have hi (a : Fin 8) := convolution_difference_bound 0 x x' r a
    (fun y => physicalLinear 0 U y a k)
    (contDiff_pi.mp (contDiff_pi.mp hd a) k).continuous
    (hs.comp_left (g := fun z : Fin 8 → Fin 3 → ℝ => z a k) (by rfl)) M hM
    (fun y => (norm_le_pi_norm (physicalLinear 0 U y a) k).trans
      ((norm_le_pi_norm (physicalLinear 0 U y) a).trans (hb y)))
    (fun y hy => hw y (fun hz => hy (congrFun (congrFun hz a) k)))
  rw [actual_field_representation U hU hc x r k,
    actual_field_representation U hU hc x' r k, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos kernel_mass_positive]
  calc
    _ ≤ (∑ a : Fin 8, |(∫ y : Point, kernel 0 (x-y) r a * physicalLinear 0 U y a k) -
        (∫ y : Point, kernel 0 (x'-y) r a * physicalLinear 0 U y a k)|) / kernelMass :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) kernel_mass_positive.le
    _ ≤ (∑ _a : Fin 8, (1088*(20736+20736):ℝ)*M*‖x-x'‖^(1/3:ℝ)) / kernelMass :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hi a)) kernel_mass_positive.le
    _ = _ := by simp [compactHolderConstant]; ring

theorem field_norm_of_row_bounds (U : Correction) (x x' : Point) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ r : Fin 8, ∀ k : Fin 3, |rowEncoding U r k x-rowEncoding U r k x'| ≤ B) :
    ‖correctionValue U x-correctionValue U x'‖ ≤ B := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro k
    have h := hb (Fin.castAdd 4 i) k
    fin_cases i <;> simpa [rowEncoding, KWA3TransverseSymmetry.fieldValue, correctionValue] using h
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro k
    have h := hb (Fin.natAdd 4 i) k
    fin_cases i <;> simpa [rowEncoding, KWA3TransverseSymmetry.fieldValue, correctionValue] using h

theorem compact_field_difference_window (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U))
    (hc : HasCompactSupport (correctionValue U)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y, ‖physicalLinear 0 U y‖ ≤ M) (x x' : Point)
    (hw : ∀ y, physicalLinear 0 U y ≠ 0 → ‖x-y‖ ≤ 1 ∧ ‖x'-y‖ ≤ 1) :
    ‖correctionValue U x-correctionValue U x'‖ ≤
      compactHolderConstant * M * ‖x-x'‖ ^ (1/3 : ℝ) := by
  apply field_norm_of_row_bounds U x x'
    (compactHolderConstant*M*‖x-x'‖^(1/3:ℝ))
    (mul_nonneg (mul_nonneg compact_holder_constant_positive.le hM)
      (Real.rpow_nonneg (norm_nonneg _) _))
  exact compact_component_difference U hU hc M hM hb x x' hw

theorem compact_field_difference (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U))
    (hc : HasCompactSupport (correctionValue U))
    (hs : tsupport (correctionValue U) ⊆ normalizedBall)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖physicalLinear 0 U y‖ ≤ M)
    (x x' : Point) (hx : x ∈ innerBall) (hx' : x' ∈ innerBall) :
    ‖correctionValue U x-correctionValue U x'‖ ≤
      compactHolderConstant * M * ‖x-x'‖ ^ (1/3 : ℝ) := by
  apply compact_field_difference_window U hU hc M hM hb x x'
  intro y hy
  have hys : y ∈ tsupport (correctionValue U) := by
    by_contra hn
    exact hy (principal_source_zero_outside U hU y hn)
  have hny : ‖y‖ < (1/4:ℝ) := by
    have he := hs hys
    change ‖(WithLp.equiv 2 Point).symm (y-0)‖ < (1/4:ℝ) at he
    simp only [sub_zero] at he
    exact (coordinate_norm_le_euclidean y).trans_lt he
  have hnx : ‖x‖ < (1/8:ℝ) := by
    change ‖(WithLp.equiv 2 Point).symm (x-0)‖ < (1/8:ℝ) at hx
    simp only [sub_zero] at hx
    exact (coordinate_norm_le_euclidean x).trans_lt hx
  have hnx' : ‖x'‖ < (1/8:ℝ) := by
    change ‖(WithLp.equiv 2 Point).symm (x'-0)‖ < (1/8:ℝ) at hx'
    simp only [sub_zero] at hx'
    exact (coordinate_norm_le_euclidean x').trans_lt hx'
  constructor
  · have h := norm_sub_le x y
    linarith
  · have h := norm_sub_le x' y
    linarith

end KWHolderCompactEstimate
