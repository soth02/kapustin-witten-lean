import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_5_01 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 4 5) t =
      (1600 : ℝ) * physical t 38 39 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 4 5 = [-2925, -2925, -665250, 2240250, -15432850, 39015650, -72852200, 111317750, -143205450, 78328100, -35700300, -105982350, 218517300, -177770150, 215008000, -41592750, -19886625, 51509625, -104749650, 29306700, -44699850, 4209300, -5751000] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (0 : Fin 4) (1 : Fin 4)
  change (100 : ℝ) * gram t 4 5 = B557.pev ([0, 0, 0, -153600, 0, 153600, 0, 307200, 0, -307200, 0, -153600, 0, 153600] : List ℤ) t at hg
  have hg' : gram t 4 5 = B557.pev ([0, 0, 0, -153600, 0, 153600, 0, 307200, 0, -307200, 0, -153600, 0, 153600] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [-2925, -2925, -665250, 2240250, -15432850, 39015650, -72852200, 111317750, -143205450, 78328100, -35700300, -105982350, 218517300, -177770150, 215008000, -41592750, -19886625, 51509625, -104749650, 29306700, -44699850, 4209300, -5751000] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 4)) (Fin.natAdd 24 (ix 5))
  rw [owned_reduced_lower_entry]
  change B557.pev [-2925, -2925, -665250, 2240250, -15432850, 39015650, -72852200, 111317750, -143205450, 78328100, -35700300, -105982350, 218517300, -177770150, 215008000, -41592750, -19886625, 51509625, -104749650, 29306700, -44699850, 4209300, -5751000] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1 : ℝ) * (gram t 4 5 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p01.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
