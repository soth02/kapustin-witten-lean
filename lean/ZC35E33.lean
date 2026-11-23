import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_3_33 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 7) t =
      (1600 : ℝ) * physical t 35 35 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 7 = [178299, 0, 1915818, -4074750, 29627515, -23560050, 40032539, -25035050, 19992207, 38139950, 66497689, 3441450, 91789215, -106092950, 2464243, -23369950, -73163326, 84115050, -57067375, 49038300, -16722150, 7398000, -1735650] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).1
    (3 : Fin 4) (3 : Fin 4)
  change (100 : ℝ) * gram t 3 3 = B557.pev ([14364, 0, 60348, 0, 1374440, 0, 1568004, 0, 453752, 0, 1568004, 0, 1374440, 0, 60348, 0, 14364] : List ℤ) t at hg
  have hg' : gram t 3 3 = B557.pev ([14364, 0, 60348, 0, 1374440, 0, 1568004, 0, 453752, 0, 1568004, 0, 1374440, 0, 60348, 0, 14364] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [178299, 0, 1915818, -4074750, 29627515, -23560050, 40032539, -25035050, 19992207, 38139950, 66497689, 3441450, 91789215, -106092950, 2464243, -23369950, -73163326, 84115050, -57067375, 49038300, -16722150, 7398000, -1735650] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 3)) (Fin.natAdd 24 (ix 3))
  rw [owned_reduced_lower_entry]
  change B557.pev [178299, 0, 1915818, -4074750, 29627515, -23560050, 40032539, -25035050, 19992207, 38139950, 66497689, 3441450, 91789215, -106092950, 2464243, -23369950, -73163326, 84115050, -57067375, 49038300, -16722150, 7398000, -1735650] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 3 3 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p33.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p33.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p33, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring

theorem entry_5_33 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 7) t =
      (1600 : ℝ) * physical t 41 41 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 7 = [178299, 0, 1915818, -4074750, 29627515, -23560050, 40032539, -25035050, 19992207, 38139950, 66497689, 3441450, 91789215, -106092950, 2464243, -23369950, -73163326, 84115050, -57067375, 49038300, -16722150, 7398000, -1735650] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (3 : Fin 4) (3 : Fin 4)
  change (100 : ℝ) * gram t 7 7 = B557.pev ([14364, 0, 60348, 0, 1374440, 0, 1568004, 0, 453752, 0, 1568004, 0, 1374440, 0, 60348, 0, 14364] : List ℤ) t at hg
  have hg' : gram t 7 7 = B557.pev ([14364, 0, 60348, 0, 1374440, 0, 1568004, 0, 453752, 0, 1568004, 0, 1374440, 0, 60348, 0, 14364] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [178299, 0, 1915818, -4074750, 29627515, -23560050, 40032539, -25035050, 19992207, 38139950, 66497689, 3441450, 91789215, -106092950, 2464243, -23369950, -73163326, 84115050, -57067375, 49038300, -16722150, 7398000, -1735650] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 7)) (Fin.natAdd 24 (ix 7))
  rw [owned_reduced_lower_entry]
  change B557.pev [178299, 0, 1915818, -4074750, 29627515, -23560050, 40032539, -25035050, 19992207, 38139950, 66497689, 3441450, 91789215, -106092950, 2464243, -23369950, -73163326, 84115050, -57067375, 49038300, -16722150, 7398000, -1735650] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 7 7 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p33.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p33.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p33, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
