import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false

open Polynomial

namespace Residue1432Aux
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem commute_eval (E h : V →L[ℝ] V) (hc : Commute E h) (p : ℝ[X]) :
    Commute E (aeval h p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using (Algebra.commutes a E).symm
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n a ih =>
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    exact Commute.mul_right (Algebra.commutes a E).symm (hc.pow_right n.succ)

theorem basis_relation (W : Finset ℝ) (w : ℝ) (hw : w ∈ W) :
    Lagrange.basis W id w * (X - C w) =
      C (Lagrange.nodalWeight W id w) * Lagrange.nodal W id := by
  classical
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hw,
    ← Lagrange.nodal_erase_eq_nodal_div hw,
    Lagrange.nodal_eq_mul_nodal_erase hw]
  simp only [id_eq]
  ring

theorem basis_left (h : V →L[ℝ] V) (W : Finset ℝ)
    (hz : aeval h (Lagrange.nodal W id) = 0) (w : ℝ) (hw : w ∈ W) (x : V) :
    aeval h (Lagrange.basis W id w) (h x) =
      w • aeval h (Lagrange.basis W id w) x := by
  have he := congrArg (aeval h) (basis_relation W w hw)
  simp only [map_mul, map_sub, aeval_X, aeval_C, hz, mul_zero] at he
  have hx := congrArg (fun T : V →L[ℝ] V => T x) he
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.algebraMap_apply, map_sub, map_smul, ContinuousLinearMap.zero_apply,
    sub_eq_zero] using hx

end Residue1432Aux

namespace Input2PoleResidue406

theorem residue_projections {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E h : V →L[ℝ] V) (hE : E * E = 1) (hEh : E * h = h * E)
    (W : Finset ℝ) (hWne : W.Nonempty)
    (hW : Polynomial.aeval h (Lagrange.nodal W id) = 0) (k : ℝ) :
    ∃ P : ℝ → Bool → (V →L[ℝ] V),
      (∀ w ∈ W, ∀ (s : Bool) (x : V),
        P w s (E (k • x + h x)) = ((if s then (1 : ℝ) else -1) * (k + w)) • P w s x) ∧
      (∀ x : V, ∑ w ∈ W, (P w true x + P w false x) = x) := by
  classical
  let L := fun w => aeval h (Lagrange.basis W id w)
  let P := fun w (s : Bool) => (1 / 2 : ℝ) • (L w + (if s then (1 : ℝ) else -1) • (L w * E))
  have hEE (x : V) : E (E x) = x := by
    exact congrArg (fun T : V →L[ℝ] V => T x) hE
  have hcomm (w : ℝ) (x : V) : L w (E x) = E (L w x) := by
    exact (congrArg (fun T : V →L[ℝ] V => T x)
      (Residue1432Aux.commute_eval E h hEh (Lagrange.basis W id w))).symm
  have hleft (w : ℝ) (hw : w ∈ W) (x : V) : L w (h x) = w • L w x :=
    Residue1432Aux.basis_left h W hW w hw x
  refine ⟨P, ?_, ?_⟩
  · intro w hw s x
    cases s <;> simp only [P, Bool.false_eq_true, ↓reduceIte,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, map_add, map_smul, hEE, hcomm, hleft w hw]
    all_goals module
  · intro x
    have hsum : ∑ w ∈ W, L w = 1 := by
      simpa only [L, map_sum, map_one] using
        congrArg (aeval h) (Lagrange.sum_basis (v := id) (fun _ _ _ _ he => he) hWne)
    have hx := congrArg (fun T : V →L[ℝ] V => T x) hsum
    have hp (w : ℝ) : P w true x + P w false x = L w x := by
      simp only [P, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply]
      module
    simpa only [hp, ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply] using hx

end Input2PoleResidue406
