import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_3_31 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 5) t =
      (1600 : ℝ) * physical t 35 33 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 5 = [6300, 0, 465450, -6497400, 5656000, -3190200, 15089875, 7545300, -23654200, 20274500, -102896500, -1447900, 19453400, -55681100, 203057150, -21884900, 63697900, 35165100, -105813950, 22284900, -65159400, 3431700, -9902025] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).1
    (3 : Fin 4) (1 : Fin 4)
  change (100 : ℝ) * gram t 3 1 = B557.pev ([0, 0, 0, -307200, 0, 307200, 0, 614400, 0, -614400, 0, -307200, 0, 307200] : List ℤ) t at hg
  have hg' : gram t 3 1 = B557.pev ([0, 0, 0, -307200, 0, 307200, 0, 614400, 0, -614400, 0, -307200, 0, 307200] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [6300, 0, 465450, -6497400, 5656000, -3190200, 15089875, 7545300, -23654200, 20274500, -102896500, -1447900, 19453400, -55681100, 203057150, -21884900, 63697900, 35165100, -105813950, 22284900, -65159400, 3431700, -9902025] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 3)) (Fin.natAdd 24 (ix 1))
  rw [owned_reduced_lower_entry]
  change B557.pev [6300, 0, 465450, -6497400, 5656000, -3190200, 15089875, 7545300, -23654200, 20274500, -102896500, -1447900, 19453400, -55681100, 203057150, -21884900, 63697900, 35165100, -105813950, 22284900, -65159400, 3431700, -9902025] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 3 1 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p13.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring

theorem entry_5_31 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 5) t =
      (1600 : ℝ) * physical t 41 39 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 5 = [6300, 0, 465450, -6497400, 5656000, -3190200, 15089875, 7545300, -23654200, 20274500, -102896500, -1447900, 19453400, -55681100, 203057150, -21884900, 63697900, 35165100, -105813950, 22284900, -65159400, 3431700, -9902025] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (3 : Fin 4) (1 : Fin 4)
  change (100 : ℝ) * gram t 7 5 = B557.pev ([0, 0, 0, -307200, 0, 307200, 0, 614400, 0, -614400, 0, -307200, 0, 307200] : List ℤ) t at hg
  have hg' : gram t 7 5 = B557.pev ([0, 0, 0, -307200, 0, 307200, 0, 614400, 0, -614400, 0, -307200, 0, 307200] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [6300, 0, 465450, -6497400, 5656000, -3190200, 15089875, 7545300, -23654200, 20274500, -102896500, -1447900, 19453400, -55681100, 203057150, -21884900, 63697900, 35165100, -105813950, 22284900, -65159400, 3431700, -9902025] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 7)) (Fin.natAdd 24 (ix 5))
  rw [owned_reduced_lower_entry]
  change B557.pev [6300, 0, 465450, -6497400, 5656000, -3190200, 15089875, 7545300, -23654200, 20274500, -102896500, -1447900, 19453400, -55681100, 203057150, -21884900, 63697900, 35165100, -105813950, 22284900, -65159400, 3431700, -9902025] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 7 5 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p13.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
