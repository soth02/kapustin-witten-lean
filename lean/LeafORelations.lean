/-
compact-leaf-o-lean-112 (extra, bounded): the pointwise matrix relations that (E-O1) consumes, as Lean bilinear
identities on ℝ^24 in the VLE input basis (the basis of `H0Flat_eq`): Clifford for p1..p3, symmetry of
B_i = p_iᵀ mass(e1,e2,e3,0), B_y = −α, massᵀmass = α².
-/
import LeafOAlgebra
import LeafOPMatrices

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLeafO112

theorem cliff_xx (d : Fin 24 → ℝ) : dot (PxV d) (PxV d) = dot d d := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PxV]; ring
theorem cliff_ww (d : Fin 24 → ℝ) : dot (PwV d) (PwV d) = dot d d := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PwV]; ring
theorem cliff_yy (d : Fin 24 → ℝ) : dot (PyV d) (PyV d) = dot d d := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PyV]; ring
theorem cliff_xw (d e : Fin 24 → ℝ) : dot (PxV d) (PwV e) + dot (PwV d) (PxV e) = 0 := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PxV, PwV]; ring
theorem cliff_xy (d e : Fin 24 → ℝ) : dot (PxV d) (PyV e) + dot (PyV d) (PxV e) = 0 := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PxV, PyV]; ring
theorem cliff_wy (d e : Fin 24 → ℝ) : dot (PwV d) (PyV e) + dot (PyV d) (PwV e) = 0 := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PwV, PyV]; ring
theorem Bx_symm (d x : Fin 24 → ℝ) : dot (PxV d) (MtV x) = dot (PxV x) (MtV d) := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PxV, MtV]; ring
theorem Bw_symm (d x : Fin 24 → ℝ) : dot (PwV d) (MtV x) = dot (PwV x) (MtV d) := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PwV, MtV]; ring
theorem By_symm (d x : Fin 24 → ℝ) : dot (PyV d) (MtV x) = dot (PyV x) (MtV d) := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PyV, MtV]; ring
theorem By_alpha (x : Fin 24 → ℝ) : dot (PyV x) (MtV x) = - dot x (alphaV x) := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [PyV, MtV, alphaV]; ring
theorem mass_sq_alpha (x : Fin 24 → ℝ) : dot (MtV x) (MtV x) = dot (alphaV x) (alphaV x) := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [MtV, alphaV]; ring

end KWLeafO112

#print axioms KWLeafO112.cliff_xx
#print axioms KWLeafO112.cliff_xw
#print axioms KWLeafO112.Bx_symm
#print axioms KWLeafO112.By_symm
#print axioms KWLeafO112.By_alpha
#print axioms KWLeafO112.mass_sq_alpha
