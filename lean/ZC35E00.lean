import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_5_00 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 4 4) t =
      (1600 : ℝ) * physical t 38 38 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 4 4 = [57762, 115524, 138978, 375732, 1199217, 2218002, 6381008, -4475936, 23451683, -25598248, 33895367, -9884168, -27920847, 34122324, -83861213, 25629600, -17319225, -4855500, 44559675, -6720300, 25405650, -1178550, 3760425] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (0 : Fin 4) (0 : Fin 4)
  change (100 : ℝ) * gram t 4 4 = B557.pev ([3582, 0, -12738, 0, 22516, 0, 15906, 0, -58532, 0, 15906, 0, 22516, 0, -12738, 0, 3582] : List ℤ) t at hg
  have hg' : gram t 4 4 = B557.pev ([3582, 0, -12738, 0, 22516, 0, 15906, 0, -58532, 0, 15906, 0, 22516, 0, -12738, 0, 3582] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [57762, 115524, 138978, 375732, 1199217, 2218002, 6381008, -4475936, 23451683, -25598248, 33895367, -9884168, -27920847, 34122324, -83861213, 25629600, -17319225, -4855500, 44559675, -6720300, 25405650, -1178550, 3760425] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 4)) (Fin.natAdd 24 (ix 4))
  rw [owned_reduced_lower_entry]
  change B557.pev [57762, 115524, 138978, 375732, 1199217, 2218002, 6381008, -4475936, 23451683, -25598248, 33895367, -9884168, -27920847, 34122324, -83861213, 25629600, -17319225, -4855500, 44559675, -6720300, 25405650, -1178550, 3760425] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1 : ℝ) * (gram t 4 4 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p00.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p00.eval t)))) * (1 : ℝ))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
