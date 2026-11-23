import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysZeroCoupledBlockExpansion578

noncomputable def coupled (A Q U : Matrix (Fin 24) (Fin 24) Real) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) Real :=
  fun i j => Fin.addCases
    (fun ri : Fin 24 => Fin.addCases (fun q : Fin 24 => A ri q)
      (fun q : Fin 24 => -(Q ri q)) j)
    (fun ri : Fin 24 => Fin.addCases (fun q : Fin 24 => -(Q ri q))
      (fun q : Fin 24 => U ri q) j) i
noncomputable def joined (d r : Fin 24 -> Real) : Fin (24 + 24) -> Real :=
  Fin.addCases d r
noncomputable def quad (A : Matrix (Fin 24) (Fin 24) Real)
    (u v : Fin 24 -> Real) : Real :=
  ∑ i : Fin 24, u i * (A.mulVec v) i

theorem upper_row (A Q U : Matrix (Fin 24) (Fin 24) Real)
    (d r : Fin 24 -> Real) (i : Fin 24) :
    (coupled A Q U *ᵥ joined d r) (i.castAdd 24) =
      (A *ᵥ d) i - (Q *ᵥ r) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, coupled, joined,
    Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem lower_row (A Q U : Matrix (Fin 24) (Fin 24) Real)
    (d r : Fin 24 -> Real) (i : Fin 24) :
    (coupled A Q U *ᵥ joined d r) (i.natAdd 24) =
      -(Q *ᵥ d) i + (U *ᵥ r) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, coupled, joined,
    Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib]

theorem coupled_expand (A Q U : Matrix (Fin 24) (Fin 24) Real)
    (d r : Fin 24 -> Real) :
    (∑ i : Fin (24 + 24), joined d r i * (coupled A Q U *ᵥ joined d r) i) =
      quad A d d - quad Q d r - quad Q r d + quad U r r := by
  rw [Fin.sum_univ_add]
  simp only [joined, Fin.addCases_left, Fin.addCases_right]
  simp only [upper_row, lower_row, mul_sub, mul_add, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, quad]
  ring

theorem quad_smul (c : Real) (A : Matrix (Fin 24) (Fin 24) Real)
    (u v : Fin 24 -> Real) : quad (c • A) u v = c * quad A u v := by
  simp [quad, Matrix.smul_mulVec_assoc, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

theorem quad_one (u : Fin 24 -> Real) : quad 1 u u = u ⬝ᵥ u := by
  simp [quad, dotProduct]

theorem quad_transpose (A : Matrix (Fin 24) (Fin 24) Real)
    (u v : Fin 24 -> Real) : quad A.transpose u v = quad A v u := by
  simp only [quad, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

theorem coupled_symmetric_expand (c : Real)
    (Q U : Matrix (Fin 24) (Fin 24) Real) (hQ : Q.transpose = Q)
    (d r : Fin 24 -> Real) :
    (∑ i : Fin (24 + 24), joined d r i * (coupled (c • 1) Q U *ᵥ joined d r) i) =
      c * (d ⬝ᵥ d) - 2 * quad Q d r + quad U r r := by
  have hcross : quad Q r d = quad Q d r := by
    simpa only [hQ] using (quad_transpose Q d r).symm
  rw [coupled_expand, quad_smul, quad_one, hcross]
  ring
end CPhysZeroCoupledBlockExpansion578
