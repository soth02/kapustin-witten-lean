/-
compact-leaf-o-lean-112, first test (frozen plan "First test"): the spectral line of leaf O in exact arithmetic.
Q = M_0ᵀM_0 + K_yᵀM_0, built from the generated maps of the pinned constructors (LeafOMatrices.lean).
-/
import LeafOMatrices

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLeafO112

/-- Euclidean pairing on `ℝ^24`. -/
def dot (x y : Fin 24 → ℝ) : ℝ := ∑ i, x i * y i

/-- `Q = M_0ᵀ M_0 + K_yᵀ M_0` (082 (E-O1)), built from the transposes, not from `α`. -/
def QV (x : Fin 24 → ℝ) : Fin 24 → ℝ := fun i => M0TV (M0V x) i + KyTV (M0V x) i

theorem alphaV_eq (x : Fin 24 → ℝ) : alphaV x = KyV (M0V x) := by
  funext i; fin_cases i <;> simp [alphaV, KyV, M0V] <;> ring

theorem QV_eq (x : Fin 24 → ℝ) : QV x = fun i => alphaV (alphaV x) i - alphaV x i := by
  funext i; fin_cases i <;> simp [QV, alphaV, M0V, M0TV, KyTV] <;> ring

/-- `Q³ − 8Q² + 12Q = 0`, i.e. spec `Q ⊆ {0, 2, 6}`. -/
theorem Q_cubic (x : Fin 24 → ℝ) :
    (fun i => QV (QV (QV x)) i - 8 * QV (QV x) i + 12 * QV x i) = 0 := by
  funext i; fin_cases i <;> simp [QV, M0V, M0TV, KyTV] <;> ring

/-- Gram certificate: `⟨x, Qx⟩ = ½|(α−1)x|² + ⅙|(α²−1)x|²` (exact polynomial identity in 24 variables). -/
theorem Q_gram (x : Fin 24 → ℝ) :
    dot x (QV x) = (1/2) * ∑ i, (alphaV x i - x i) ^ 2
      + (1/6) * ∑ i, (alphaV (alphaV x) i - x i) ^ 2 := by
  simp only [dot, QV, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [alphaV, M0V, M0TV, KyTV]
  ring

theorem Q_nonneg (x : Fin 24 → ℝ) : 0 ≤ dot x (QV x) := by
  rw [Q_gram]; positivity

/-- Mis-scaled mutant `M_0ᵀM_0 + 3 K_yᵀM_0` (= α² − 3α): indefinite, explicit negative vector. -/
def Q3V (x : Fin 24 → ℝ) : Fin 24 → ℝ := fun i => M0TV (M0V x) i + 3 * KyTV (M0V x) i

def negWitness : Fin 24 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0]

theorem Q3_indefinite : dot negWitness (Q3V negWitness) = -48 := by
  simp only [dot, Q3V, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [negWitness, M0V, M0TV, KyTV]
  norm_num

/-- The plan's sign-flip mutant `M_0ᵀM_0 − K_yᵀM_0 = α² + α` is NOT indefinite: it has the same Gram form
with `α ↦ −α` (spec `α` is symmetric under `λ ↦ −λ`). Recorded as a control finding. -/
def QflipV (x : Fin 24 → ℝ) : Fin 24 → ℝ := fun i => M0TV (M0V x) i - KyTV (M0V x) i

theorem Qflip_gram (x : Fin 24 → ℝ) :
    dot x (QflipV x) = (1/2) * ∑ i, (alphaV x i + x i) ^ 2
      + (1/6) * ∑ i, (alphaV (alphaV x) i - x i) ^ 2 := by
  simp only [dot, QflipV, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [alphaV, M0V, M0TV, KyTV]
  ring

end KWLeafO112

#print axioms KWLeafO112.QV_eq
#print axioms KWLeafO112.Q_cubic
#print axioms KWLeafO112.Q_gram
#print axioms KWLeafO112.Q_nonneg
#print axioms KWLeafO112.Q3_indefinite
#print axioms KWLeafO112.Qflip_gram
