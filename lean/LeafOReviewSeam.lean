/-
Review compact-leaf-o-lean-112 (reviewer-owned probe). Seam gap in the submission: the spectral line (QV, Q_nonneg)
is stated on the generated maps M0V/KyTV/M0TV, while the corpus link H0Flat_eq lands on PxV/PwV/PyV/MtV.
No submitted theorem ties the two families. These close that seam in the kernel.
-/
import LeafOAlgebra
import LeafOPMatrices

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLeafO112Review
open KWLeafO112

/-- `M_0 = p0ᵀ · mass(e1,e2,e3,0)` as maps. -/
theorem M0_seam (x : Fin 24 → ℝ) : M0V x = P0TV (MtV x) := by
  funext i; fin_cases i <;> simp [M0V, P0TV, MtV] <;> ring

/-- `K_y = p0ᵀ · p3` as maps. -/
theorem Ky_seam (x : Fin 24 → ℝ) : KyV x = P0TV (PyV x) := by
  funext i; fin_cases i <;> simp [KyV, P0TV, PyV] <;> ring

/-- The (E-O1) potential in the corpus-linked basis of `H0Flat_eq`: `⟨x,Qx⟩ = |mass x|² + ⟨p3 x, mass x⟩`. -/
theorem Q_corpus_form (x : Fin 24 → ℝ) :
    dot x (QV x) = dot (MtV x) (MtV x) + dot (PyV x) (MtV x) := by
  simp only [dot, QV, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [M0V, M0TV, KyTV, MtV, PyV]
  ring

theorem Q_corpus_nonneg (x : Fin 24 → ℝ) : 0 ≤ dot (MtV x) (MtV x) + dot (PyV x) (MtV x) := by
  rw [← Q_corpus_form]; exact Q_nonneg x

/-- Sharpness of `Q ≥ 0`: the producer's α-eigenvector (eigenvalue 1) lies in ker Q, and `Q e₀ · e₀ = 2`.
So `Q` alone cannot control `|f|²/y²` (082: Hardy is load-bearing), and `Q_nonneg` is not a statement about `Q = 0`. -/
def e0 : Fin 24 → ℝ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem Q_kernel_and_positive : dot negWitness (QV negWitness) = 0 ∧ dot e0 (QV e0) = 2 := by
  constructor
  · simp only [dot, QV, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [negWitness, M0V, M0TV, KyTV]; norm_num
  · simp only [dot, QV, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [e0, M0V, M0TV, KyTV]; norm_num

end KWLeafO112Review

#print axioms KWLeafO112Review.M0_seam
#print axioms KWLeafO112Review.Ky_seam
#print axioms KWLeafO112Review.Q_corpus_form
#print axioms KWLeafO112Review.Q_corpus_nonneg
#print axioms KWLeafO112Review.Q_kernel_and_positive
