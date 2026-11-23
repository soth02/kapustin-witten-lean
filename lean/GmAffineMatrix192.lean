import GmAffineScalar192
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
open scoped BigOperators
namespace GmAffineMatrix192
theorem ordered_affine_sixjet
    (A B : Matrix (Fin 24) (Fin 24) ℂ)
    (K : ℝ → Matrix (Fin 24) (Fin 24) ℂ)
    (hK : ∀ i j : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t i j) 0)
    (m : ℕ) (hm : 1 ≤ m) (hm6 : m ≤ 6) (p q : Fin 24) :
    iteratedDeriv m
      (fun t : ℝ => ((A + (t : ℂ) • B) * K t) p q) 0 =
      (∑ h : Fin 24, A p h *
        iteratedDeriv m (fun t : ℝ => K t h q) 0) +
      (m : ℂ) * (∑ h : Fin 24, B p h *
        iteratedDeriv (m - 1) (fun t : ℝ => K t h q) 0) := by
  let F : Fin 24 → ℝ → ℂ := fun h t => (A p h + (t : ℂ) * B p h) * K t h q
  have hF (h : Fin 24) : ContDiffAt ℝ m (F h) 0 := by
    exact ((contDiffAt_const.add ((GmAffineScalar192.cast_cd _ 0).mul
      contDiffAt_const)).mul (hK h q)).of_le (by exact_mod_cast hm6)
  have hs (s : Finset (Fin 24)) :
      ContDiffAt ℝ m (fun t => ∑ h ∈ s, F h t) 0 ∧
      iteratedDeriv m (fun t => ∑ h ∈ s, F h t) 0 =
        ∑ h ∈ s, iteratedDeriv m (F h) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contDiffAt_const, ?_⟩
      simpa only [zero_mul] using congrFun
        (GmAffineScalar192.const_mul_jet m 0 (fun _ : ℝ => (0 : ℂ))) 0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine ⟨(hF a).add ih.1, ?_⟩
      exact (iteratedDeriv_add (hF a) ih.1).trans (congrArg _ ih.2)
  have he : (fun t : ℝ => ((A + (t : ℂ) • B) * K t) p q) =
      (fun t => ∑ h : Fin 24, F h t) := by
    funext t
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, F]
  rw [he, (hs Finset.univ).2]
  simp only [F]
  simp_rw [GmAffineScalar192.affine_sixjet (fun t => K t _ q) _ _ 0 (hK _ q) m hm hm6]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  ring
end GmAffineMatrix192
