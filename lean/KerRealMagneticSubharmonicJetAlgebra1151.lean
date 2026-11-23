import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace KerRealMagneticSubharmonicJetAlgebra1151

theorem magnetic_completion_of_squares1151
    (q0 q1 : ℝ)
    (q0_0 q0_1 q0_2 q1_0 q1_1 q1_2 : ℝ)
    (q0_00 q0_01 q0_10 q0_11 q0_22 : ℝ)
    (q1_00 q1_01 q1_10 q1_11 q1_22 : ℝ)
    (g0 g1 g2 : ℝ)
    (u00 u01 u10 u11 u22 : ℝ)
    (A B C D : ℝ)
    (A_0 A_1 B_0 B_1 C_2 D_2 : ℝ)
    (r0 r1 Vexp : ℝ)
    (hq0_comm : q0_01 = q0_10)
    (hq1_comm : q1_01 = q1_10)
    (hu_comm : u01 = u10)
    (hA : A = (q0_0 + g0 * q0) + (q1_1 + g1 * q1))
    (hB : B = (q0_1 + g1 * q0) - (q1_0 + g0 * q1))
    (hC : C = q0_2 + g2 * q0)
    (hD : D = -(q1_2 + g2 * q1))
    (hA_0 : A_0 = (q0_00 + u00 * q0 + g0 * q0_0) + (q1_01 + u01 * q1 + g1 * q1_0))
    (hA_1 : A_1 = (q0_10 + u10 * q0 + g0 * q0_1) + (q1_11 + u11 * q1 + g1 * q1_1))
    (hB_0 : B_0 = (q0_01 + u01 * q0 + g1 * q0_0) - (q1_00 + u00 * q1 + g0 * q1_0))
    (hB_1 : B_1 = (q0_11 + u11 * q0 + g1 * q0_1) - (q1_10 + u10 * q1 + g0 * q1_1))
    (hC_2 : C_2 = q0_22 + u22 * q0 + g2 * q0_2)
    (hD_2 : D_2 = -(q1_22 + u22 * q1 + g2 * q1_2))
    (hr0 : r0 = A_0 + B_1 + C_2 - g0 * A - g1 * B - g2 * C)
    (hr1 : r1 = A_1 - B_0 - D_2 - g1 * A + g0 * B + g2 * D) :
    let lap_h := 2 * (q0 * (q0_00 + q0_11 + q0_22) + q1 * (q1_00 + q1_11 + q1_22) +
      (q0_0^2 + q0_1^2 + q0_2^2 + q1_0^2 + q1_1^2 + q1_2^2))
    let mag_rhs := (q0_0 + g1 * q1)^2 + (q1_0 - g1 * q0)^2 +
      (q0_1 - g0 * q1)^2 + (q1_1 + g0 * q0)^2 +
      q0_2^2 + q1_2^2 + (g2^2 - (u00 + u11 + u22)) * (q0^2 + q1^2)
    (1 / 2 : ℝ) * lap_h - (q0 * r0 + q1 * r1) = mag_rhs ∧
    (r0 = 0 → r1 = 0 → (u00 + u11 + u22) + Vexp = 0 → 0 ≤ Vexp → 0 ≤ lap_h) := by
  dsimp only
  have hid : (1 / 2 : ℝ) * (2 * (q0 * (q0_00 + q0_11 + q0_22) + q1 * (q1_00 + q1_11 + q1_22) +
      (q0_0^2 + q0_1^2 + q0_2^2 + q1_0^2 + q1_1^2 + q1_2^2))) - (q0 * r0 + q1 * r1) = ((q0_0 + g1 * q1)^2 + (q1_0 - g1 * q0)^2 +
      (q0_1 - g0 * q1)^2 + (q1_1 + g0 * q0)^2 +
      q0_2^2 + q1_2^2 + (g2^2 - (u00 + u11 + u22)) * (q0^2 + q1^2)) := by
    rw [hr0, hr1, hA_0, hA_1, hB_0, hB_1, hC_2, hD_2, hA, hB, hC, hD,
      hq0_comm, hq1_comm, hu_comm]
    ring
  refine ⟨hid, ?_⟩
  intro hz0 hz1 hV hVpos
  have hcoeff : 0 ≤ g2^2 - (u00 + u11 + u22) := by
    linarith only [hV, hVpos, sq_nonneg g2]
  have hmag : 0 ≤ ((q0_0 + g1 * q1)^2 + (q1_0 - g1 * q0)^2 +
      (q0_1 - g0 * q1)^2 + (q1_1 + g0 * q0)^2 +
      q0_2^2 + q1_2^2 + (g2^2 - (u00 + u11 + u22)) * (q0^2 + q1^2)) := by positivity
  rw [hz0, hz1] at hid
  linarith only [hid, hmag]

end KerRealMagneticSubharmonicJetAlgebra1151
