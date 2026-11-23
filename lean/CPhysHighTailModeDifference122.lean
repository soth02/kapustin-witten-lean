import CPhysHighTailBracket106
import CPhysFrameMatrixActionLinearity108
import CPhysModeQuadratic122

set_option autoImplicit false
open scoped BigOperators
namespace CPhysHighTailModeDifference122
theorem tail_mode_difference_identity (n : ℤ) (h : ℝ) (u : KWCPhys363.C24) :
    (KWCPhys363.square (fun k => Complex.I * (n : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k +
          (KWCPhys363.a h : ℂ) * KWCPhys363.mv KWCPhys363.L u k) -
        (1 / 16 : ℝ) * KWCPhys363.square (fun k => Complex.I * (n : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k)) -
      (KWCPhys363.square (fun k => Complex.I * ((4 : ℤ) : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k +
          (KWCPhys363.a h : ℂ) * KWCPhys363.mv KWCPhys363.L u k) -
        (1 / 16 : ℝ) * KWCPhys363.square (fun k => Complex.I * ((4 : ℤ) : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k)) =
      ((n : ℝ) - 4) *
        (∑ k : Fin 24, starRingEnd ℂ (u k) *
          (((((15 / 16 : ℝ) * ((n : ℝ) + 4) : ℝ) : ℂ) • u -
            (2 * Complex.I) •
              KWCPhys363.mv
                ((15 / 16 : ℝ) • KWCPhys363.G +
                  KWCPhys363.a h • KWCPhys363.L) u) k)).re := by
  simp only [← Complex.ofReal_intCast]
  simp_rw [add_assoc]
  rw [CPhysModeQuadratic122.vector_mode_square,
    CPhysModeQuadratic122.vector_mode_square,
    CPhysModeQuadratic122.vector_mode_square,
    CPhysModeQuadratic122.vector_mode_square,
    CPhysHighTailBracket106.quadratic_expansion,
    CPhysFrameMatrixActionLinearity108.mv_add_mat,
    CPhysFrameMatrixActionLinearity108.mv_smul_mat,
    CPhysFrameMatrixActionLinearity108.mv_smul_mat]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [CPhysModeQuadratic122.pairing_linear]
  have hw := CPhysModeQuadratic122.pairing_linear 1 (KWCPhys363.a h)
    u (KWCPhys363.mv KWCPhys363.G u) (KWCPhys363.mv KWCPhys363.L u)
  simp only [Complex.ofReal_one, one_mul] at hw
  rw [hw]
  ring
theorem tail_mode_monotone
    (n : ℤ) (hn : 4 ≤ n) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (u : KWCPhys363.C24) :
    (KWCPhys363.square (fun k => Complex.I * ((4 : ℤ) : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k +
          (KWCPhys363.a h : ℂ) * KWCPhys363.mv KWCPhys363.L u k) -
        (1 / 16 : ℝ) * KWCPhys363.square (fun k => Complex.I * ((4 : ℤ) : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k)) +
      ((n : ℝ) - 4) * ((7 / 2 : ℝ) * KWCPhys363.square u) ≤
    KWCPhys363.square (fun k => Complex.I * (n : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k +
          (KWCPhys363.a h : ℂ) * KWCPhys363.mv KWCPhys363.L u k) -
        (1 / 16 : ℝ) * KWCPhys363.square (fun k => Complex.I * (n : ℂ) * u k +
          KWCPhys363.mv KWCPhys363.G u k) := by
  have hid := tail_mode_difference_identity n h u
  have hbound := CPhysHighTailBracket106.high_tail_bracket_lower_bound n hn h hh0 hh1 u
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hscaled := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hn')
  linarith
end CPhysHighTailModeDifference122
