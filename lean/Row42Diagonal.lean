import Row42Physical
import Row42Products
import Row42Binding
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557DenseRow18Imag336
open CPhysUnit557DenseRows18Polynomial285

theorem lambda0 (j : Fin 48) : Λ 0 j = (if j = 0 then 1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_0 j

theorem lambda9 (j : Fin 48) : Λ 9 j = (if j = 9 then 1 else 0) + (if j = 42 then -1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_9 j

theorem lambda14 (j : Fin 48) : Λ 14 j = (if j = 14 then 1 else 0) + (if j = 37 then 1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_14 j

theorem lambda16 (j : Fin 48) : Λ 16 j = (if j = 16 then 1 else 0) + (if j = 41 then -1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_16 j

theorem lambda27 (j : Fin 48) : Λ 27 j = (if j = 27 then 1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_27 j

theorem lambda37 (j : Fin 48) : Λ 37 j = (if j = 37 then 1 else 0) + (if j = 14 then 1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_37 j

theorem lambda41 (j : Fin 48) : Λ 41 j = (if j = 41 then 1 else 0) + (if j = 16 then -1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_41 j

theorem lambda42 (j : Fin 48) : Λ 42 j = (if j = 42 then 1 else 0) + (if j = 9 then -1 else 0) := CPhysUnit557DenseRows14Polynomial279.lam_42 j

set_option maxHeartbeats 600000 in
theorem entry42_42 (z : ℝ) : Q z 42 42 = Pclear z 42 42 := by
  rw [q_42_42, pclear42_compact]
  simp only [numerator42, mode42, aLambda42, aSquare42]
  norm_num [lambda0,
    lambda9,
    lambda14,
    lambda16,
    lambda27,
    lambda37,
    lambda41,
    lambda42,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a_42_0, a_42_9, a_42_14, a_42_16, a_42_27, a_42_37,
    a_42_41, a_42_42, a_0_42, a_9_42, a_14_42, a_16_42,
    a_27_42, a_37_42, a_41_42, b_42_42]
  norm_num [B557.pev, α, δ]
  simp only [e, d, b, k]
  ring

end CPhysUnit557DenseRow18Imag336
