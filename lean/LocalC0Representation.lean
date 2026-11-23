import HolderCompactEstimate
import A3EuclideanCoordinates

/-! The actual compact KW representation under three integrable scalar
majorants. This consumer retains every connection and Higgs component. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWLocalC0Representation
open KWTargetPerturbation KWA1Operator KWDiracKernel KWHolderFieldEncoding
open KWAlignedAugmentedSource
open KWHolderCutoffLocalization KWHolderCutoffSource KWKernelActualRows
open KWA3EuclideanCoordinates MeasureTheory Set
open scoped ContDiff

theorem field_norm_of_absolute_rows (U : Correction) (x : Point) (B : ℝ) (hB : 0≤B)
    (hb : ∀r : Fin 8,∀k : Fin 3,|rowEncoding U r k x|≤B) :
    ‖correctionValue U x‖≤B := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro k
    have h := hb (Fin.castAdd 4 i) k
    fin_cases i <;> simpa [rowEncoding,KWA3TransverseSymmetry.fieldValue,correctionValue] using h
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro k
    have h := hb (Fin.natAdd 4 i) k
    fin_cases i <;> simpa [rowEncoding,KWA3TransverseSymmetry.fieldValue,correctionValue] using h

theorem compact_three_majorants (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U))
    (hc : HasCompactSupport (correctionValue U)) (x : Point)
    (f g h : Point→ℝ) (A B C : ℝ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hb : ∀y,‖physicalLinear 0 U y‖≤|f y|+|g y|+|h y|)
    (hf : ∀r c : Fin 8, Integrable (fun y=>|kernel 0 (x-y) r c| *|f y|) ∧
      (∫y,|kernel 0 (x-y) r c| *|f y|)≤A)
    (hg : ∀r c : Fin 8, Integrable (fun y=>|kernel 0 (x-y) r c| *|g y|) ∧
      (∫y,|kernel 0 (x-y) r c| *|g y|)≤B)
    (hh : ∀r c : Fin 8, Integrable (fun y=>|kernel 0 (x-y) r c| *|h y|) ∧
      (∫y,|kernel 0 (x-y) r c| *|h y|)≤C) :
    ‖correctionValue U x‖≤8*(A+B+C)/kernelMass := by
  apply field_norm_of_absolute_rows U x _
    (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg hA hB) hC))
      kernel_mass_positive.le)
  intro r k
  have hd := principal_source_smooth U hU
  have hs := principal_source_compact U hU hc
  have hi (c : Fin 8) := reflected_kernel_integrable 0 x r c
    (fun y=>physicalLinear 0 U y c k)
    (contDiff_pi.mp (contDiff_pi.mp hd c) k).continuous
    (hs.comp_left (g:=fun z : Value=>z c k) (by rfl))
  have he (c : Fin 8) : |∫y,kernel 0 (x-y) r c*physicalLinear 0 U y c k|≤A+B+C := by
    calc
      _ ≤ ∫y,‖kernel 0 (x-y) r c*physicalLinear 0 U y c k‖ := norm_integral_le_integral_norm _
      _ ≤ ∫y,(|kernel 0 (x-y) r c| *|f y|+
          |kernel 0 (x-y) r c| *|g y|)+|kernel 0 (x-y) r c| *|h y| := by
        apply integral_mono (hi c).norm (((hf r c).1.add (hg r c).1).add (hh r c).1)
        intro y
        dsimp only [Pi.add_apply]
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        calc
          _ ≤ |kernel 0 (x-y) r c| *(|f y|+|g y|+|h y|) :=
            mul_le_mul_of_nonneg_left ((norm_le_pi_norm (physicalLinear 0 U y c) k).trans
              ((norm_le_pi_norm (physicalLinear 0 U y) c).trans (hb y))) (abs_nonneg _)
          _ = _ := by ring
      _ = (∫y,|kernel 0 (x-y) r c| *|f y|)+
          (∫y,|kernel 0 (x-y) r c| *|g y|)+(∫y,|kernel 0 (x-y) r c| *|h y|) := by
        have hsum := integral_add ((hf r c).1.add (hg r c).1) (hh r c).1
        have hsum2 := integral_add (hf r c).1 (hg r c).1
        simp only [Pi.add_apply] at hsum hsum2
        rw [hsum,hsum2]
      _ ≤ _ := add_le_add (add_le_add (hf r c).2 (hg r c).2) (hh r c).2
  rw [actual_field_representation U hU hc x r k,abs_div,abs_of_pos kernel_mass_positive]
  calc
    _ ≤ (∑c : Fin 8, |∫y,kernel 0 (x-y) r c*physicalLinear 0 U y c k|)/kernelMass :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) kernel_mass_positive.le
    _ ≤ (∑_c : Fin 8,(A+B+C))/kernelMass :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun c _=>he c)) kernel_mass_positive.le
    _ = _ := by simp; ring

end KWLocalC0Representation
