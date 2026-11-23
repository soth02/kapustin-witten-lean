import CPhysLiteralSignedPotentialQuadratic223
import K016Cert
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysTail016IsolatedRows231
noncomputable def alpha (z : ℝ) : ℝ :=
  1020*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  288*(1-z^2)^6*(1+z^2)^2 +
  (1-z^2)^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  39*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
noncomputable def beta (z : ℝ) : ℝ :=
  480*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2
noncomputable def scale (z : ℝ) : ℝ :=
  64*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2

theorem q_list6 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 6 j.val =
      if j = 6 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] else if j = 45 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else [] := by
  decide +kernel

theorem q_row6 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 6 j.val) z =
      if j = 6 then alpha z else if j = 45 then beta z else 0 := by
  rw [q_list6]
  split_ifs <;> simp [B557.pev, alpha, beta] <;> ring

theorem q_list21 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 21 j.val =
      if j = 21 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] else if j = 30 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else [] := by
  decide +kernel

theorem q_row21 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 21 j.val) z =
      if j = 21 then alpha z else if j = 30 then -beta z else 0 := by
  rw [q_list21]
  split_ifs <;> simp [B557.pev, alpha, beta] <;> ring

theorem q_list30 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 30 j.val =
      if j = 30 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] else if j = 21 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else [] := by
  decide +kernel

theorem q_row30 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 30 j.val) z =
      if j = 30 then alpha z else if j = 21 then -beta z else 0 := by
  rw [q_list30]
  split_ifs <;> simp [B557.pev, alpha, beta] <;> ring

theorem q_list45 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 45 j.val =
      if j = 45 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] else if j = 6 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else [] := by
  decide +kernel

theorem q_row45 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 45 j.val) z =
      if j = 45 then alpha z else if j = 6 then beta z else 0 := by
  rw [q_list45]
  split_ifs <;> simp [B557.pev, alpha, beta] <;> ring

end CPhysTail016IsolatedRows231
