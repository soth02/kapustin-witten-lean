import CPhysData
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysUnitRealCurrentJet107
theorem real48_quadratic_current_hasDerivAt
    (g : ℝ → Fin 48 → ℝ) (S : ℝ → Matrix (Fin 48) (Fin 48) ℝ)
    (g' : Fin 48 → ℝ) (S' : Matrix (Fin 48) (Fin 48) ℝ) (x : ℝ)
    (hg : ∀ i, HasDerivAt (fun y => g y i) (g' i) x)
    (hS : ∀ i k, HasDerivAt (fun y => S y i k) (S' i k) x)
    (hsym : (S x).transpose = S x) :
    HasDerivAt (fun y => ∑ i : Fin 48, g y i * ((S y).mulVec (g y)) i)
      (2 * (∑ i : Fin 48, g' i * ((S x).mulVec (g x)) i) +
        ∑ i : Fin 48, g x i * (S'.mulVec (g x)) i) x := by
  -- entrywise symmetry of S x
  have hs : ∀ i k, S x i k = S x k i := fun i k => by
    have h := congrFun (congrFun hsym i) k
    rw [Matrix.transpose_apply] at h
    exact h.symm
  -- derivative of each coordinate of S y *ᵥ g y = Σ_k S y i k * g y k
  have hmv : ∀ i, HasDerivAt (fun y => ((S y).mulVec (g y)) i)
      (∑ k : Fin 48, (S' i k * g x k + S x i k * g' k)) x := by
    intro i
    have h := HasDerivAt.sum (u := Finset.univ) (fun k _ => (hS i k).mul (hg k))
    simpa only [Matrix.mulVec, dotProduct] using h
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => (hg i).mul (hmv i))
  refine h.congr_deriv ?_
  -- the cross term, moved onto g' by Finset.sum_comm and symmetry
  have hswap : ∑ i : Fin 48, g x i * ∑ k : Fin 48, S x i k * g' k
      = ∑ i : Fin 48, g' i * ((S x).mulVec (g x)) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [hs i k]
    ring
  calc ∑ i : Fin 48, (g' i * ((S x).mulVec (g x)) i
          + g x i * ∑ k : Fin 48, (S' i k * g x k + S x i k * g' k))
        = ∑ i : Fin 48, g' i * ((S x).mulVec (g x)) i
          + ∑ i : Fin 48, g x i * (S'.mulVec (g x)) i
          + ∑ i : Fin 48, g x i * ∑ k : Fin 48, S x i k * g' k := by
          simp only [Finset.sum_add_distrib, mul_add, Matrix.mulVec, dotProduct]
          ring
      _ = 2 * (∑ i : Fin 48, g' i * ((S x).mulVec (g x)) i) +
            ∑ i : Fin 48, g x i * (S'.mulVec (g x)) i := by
          rw [hswap]
          ring
end CPhysUnitRealCurrentJet107
