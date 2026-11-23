import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_3_22 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 6 6) t =
      (1600 : ℝ) * physical t 34 34 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 6 6 = [90387, 0, 381615, -216450, 3296647, -1639650, 5657705, -3540050, 2150220, 606950, 794380, 9857850, -982628, 8337250, -4937560, -3224950, -666263, -6931950, 4313725, -2876400, 2498325, -372600, 379575] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).1
    (2 : Fin 4) (2 : Fin 4)
  change (100 : ℝ) * gram t 2 2 = B557.pev ([3582, 0, -5610, 0, 84292, 0, 211530, 0, 223420, 0, 211530, 0, 84292, 0, -5610, 0, 3582] : List ℤ) t at hg
  have hg' : gram t 2 2 = B557.pev ([3582, 0, -5610, 0, 84292, 0, 211530, 0, 223420, 0, 211530, 0, 84292, 0, -5610, 0, 3582] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [90387, 0, 381615, -216450, 3296647, -1639650, 5657705, -3540050, 2150220, 606950, 794380, 9857850, -982628, 8337250, -4937560, -3224950, -666263, -6931950, 4313725, -2876400, 2498325, -372600, 379575] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 2)) (Fin.natAdd 24 (ix 2))
  rw [owned_reduced_lower_entry]
  change B557.pev [90387, 0, 381615, -216450, 3296647, -1639650, 5657705, -3540050, 2150220, 606950, 794380, 9857850, -982628, 8337250, -4937560, -3224950, -666263, -6931950, 4313725, -2876400, 2498325, -372600, 379575] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 2 2 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p22.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p22.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring

theorem entry_5_22 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 6 6) t =
      (1600 : ℝ) * physical t 40 40 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 6 6 = [90387, 0, 381615, -216450, 3296647, -1639650, 5657705, -3540050, 2150220, 606950, 794380, 9857850, -982628, 8337250, -4937560, -3224950, -666263, -6931950, 4313725, -2876400, 2498325, -372600, 379575] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (2 : Fin 4) (2 : Fin 4)
  change (100 : ℝ) * gram t 6 6 = B557.pev ([3582, 0, -5610, 0, 84292, 0, 211530, 0, 223420, 0, 211530, 0, 84292, 0, -5610, 0, 3582] : List ℤ) t at hg
  have hg' : gram t 6 6 = B557.pev ([3582, 0, -5610, 0, 84292, 0, 211530, 0, 223420, 0, 211530, 0, 84292, 0, -5610, 0, 3582] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [90387, 0, 381615, -216450, 3296647, -1639650, 5657705, -3540050, 2150220, 606950, 794380, 9857850, -982628, 8337250, -4937560, -3224950, -666263, -6931950, 4313725, -2876400, 2498325, -372600, 379575] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 6)) (Fin.natAdd 24 (ix 6))
  rw [owned_reduced_lower_entry]
  change B557.pev [90387, 0, 381615, -216450, 3296647, -1639650, 5657705, -3540050, 2150220, 606950, 794380, 9857850, -982628, 8337250, -4937560, -3224950, -666263, -6931950, 4313725, -2876400, 2498325, -372600, 379575] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 6 6 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p22.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p22.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
