import CPhysTail016Gram231
import CPhysTail016Polynomials231
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016IsolatedRows231

theorem clear_diagonal (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * diagonal (2*z/(1+z^2)) = alpha z := by
  have hc := CPhysHalfAngleChart144.half_angle_chart z hz0 hz1
  dsimp only at hc
  rcases hc with ⟨_, _, hp, hs, hq, _⟩
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold diagonal
  rw [hp, hs, hq]
  unfold scale alpha
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_coupling (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (15/2 * (p (2*z/(1+z^2)))⁻¹) = beta z := by
  have hc := CPhysHalfAngleChart144.half_angle_chart z hz0 hz1
  dsimp only at hc
  have hp := hc.2.2.1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  rw [hp]
  unfold scale beta
  field_simp [hd, hb]
  <;> ring

theorem scale_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < scale z := by
  have hb : 0 < 1-z^2 := by nlinarith
  unfold scale
  positivity

end CPhysTail016IsolatedRows231
