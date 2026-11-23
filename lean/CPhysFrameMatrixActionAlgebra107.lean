import CPhysData

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysFrameMatrixActionAlgebra107
theorem mv_mul (B C : KWCPhys363.Mat24) (u : KWCPhys363.C24) :
    KWCPhys363.mv (B * C) u = KWCPhys363.mv B (KWCPhys363.mv C u) := by
  funext i
  simp only [KWCPhys363.mv, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
theorem mv_one (u : KWCPhys363.C24) : KWCPhys363.mv 1 u = u := by
  funext i
  simp only [KWCPhys363.mv, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp
theorem mv_transpose_pairing (B : KWCPhys363.Mat24) (u w : KWCPhys363.C24) :
    (∑ k : Fin 24, starRingEnd ℂ (u k) * KWCPhys363.mv B w k) =
      ∑ m : Fin 24, starRingEnd ℂ (KWCPhys363.mv B.transpose u m) * w m := by
  simp only [KWCPhys363.mv, Matrix.transpose_apply, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
end CPhysFrameMatrixActionAlgebra107
