import KerRealFirstTestIntegrability945
import KerRealCompactComponentTests943
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace KerRealVectorKernelConvergence952
abbrev Z := KerRealE1SymbolBridge924.Z
abbrev E := KerRealE1SymbolBridge924.E

/-- Reflected scalar convergence: `kappa (z - q) i` times an actual first coordinate
derivative of a coordinate of `G`, at every center `z`. The test
`psi t = D_j G_b (z - t)` is smooth and compact by accepted943 and the affine
homeomorphism `t ↦ z - t`; accepted945's first conjunct gives integrability of
`kappa t i * psi t`, which `Integrable.comp_sub_left` transports along the
measure-preserving reflection `q ↦ z - q`. -/
theorem reflected_scalar_integrable
    (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : Z) (i j : Fin 3) (b : Fin 4) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.kappa (z - q) i *
      KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) (volume : Measure Z) := by
  have hD := (KerRealCompactComponentTests943.component_derivative_tests G hG hGc).2 j b
  let psi : Z → ℝ := fun t =>
    KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) (z - t) j
  have hpsi : ContDiff ℝ (∞ : WithTop ℕ∞) psi :=
    hD.1.comp (contDiff_const.sub contDiff_id)
  have hpsic : HasCompactSupport psi := hD.2.comp_homeomorph (Homeomorph.subLeft z)
  have h1 := (KerRealFirstTestIntegrability945.newtonian_first_test_integrable i psi
    hpsi hpsic).1
  have h2 := h1.comp_sub_left z
  have he : (fun t : Z => KerRealPuncturedKernel933.kappa (z - t) i * psi (z - t)) =
      (fun q : Z => KerRealPuncturedKernel933.kappa (z - q) i *
        KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) := by
    funext t
    simp only [psi, sub_sub_cancel]
  rw [he] at h2
  exact h2

/-- The four literal924 principal coordinates, by definitional unfolding. -/
theorem principal_apply_zero (F : Z → E) (q : Z) :
    KerRealE1SymbolBridge924.principal F q 0 =
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 0) q 0 +
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 1) q 1 +
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 2) q 2 := rfl
theorem principal_apply_one (F : Z → E) (q : Z) :
    KerRealE1SymbolBridge924.principal F q 1 =
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 0) q 1 -
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 1) q 0 -
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 3) q 2 := rfl
theorem principal_apply_two (F : Z → E) (q : Z) :
    KerRealE1SymbolBridge924.principal F q 2 =
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 1) q 2 -
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 2) q 1 -
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 3) q 0 := rfl
theorem principal_apply_three (F : Z → E) (q : Z) :
    KerRealE1SymbolBridge924.principal F q 3 =
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 0) q 2 -
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 2) q 0 +
      KerRealE1SymbolBridge924.coordDeriv (fun p => F p 3) q 1 := rfl

/-- Each Euclidean coordinate of `kappa (z - q) i • principal G q` is integrable: it is
the literal924 signed sum of reflected scalar products. -/
theorem smul_principal_coord_integrable
    (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : Z) (i : Fin 3) (k : Fin 4) :
    Integrable (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
      KerRealE1SymbolBridge924.principal G q) k) (volume : Measure Z) := by
  have hS := reflected_scalar_integrable G hG hGc z i
  have h0 : Integrable (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
      KerRealE1SymbolBridge924.principal G q) 0) (volume : Measure Z) := by
    have he : (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
        KerRealE1SymbolBridge924.principal G q) 0) = fun q : Z =>
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 0) q 0 +
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 1) q 1 +
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 2) q 2 := by
      funext q
      rw [PiLp.smul_apply, principal_apply_zero, smul_eq_mul]
      ring
    rw [he]
    exact ((hS 0 0).add (hS 1 1)).add (hS 2 2)
  have h1 : Integrable (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
      KerRealE1SymbolBridge924.principal G q) 1) (volume : Measure Z) := by
    have he : (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
        KerRealE1SymbolBridge924.principal G q) 1) = fun q : Z =>
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 0) q 1 -
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 1) q 0 -
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 3) q 2 := by
      funext q
      rw [PiLp.smul_apply, principal_apply_one, smul_eq_mul]
      ring
    rw [he]
    exact ((hS 1 0).sub (hS 0 1)).sub (hS 2 3)
  have h2 : Integrable (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
      KerRealE1SymbolBridge924.principal G q) 2) (volume : Measure Z) := by
    have he : (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
        KerRealE1SymbolBridge924.principal G q) 2) = fun q : Z =>
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 1) q 2 -
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 2) q 1 -
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 3) q 0 := by
      funext q
      rw [PiLp.smul_apply, principal_apply_two, smul_eq_mul]
      ring
    rw [he]
    exact ((hS 2 1).sub (hS 1 2)).sub (hS 0 3)
  have h3 : Integrable (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
      KerRealE1SymbolBridge924.principal G q) 3) (volume : Measure Z) := by
    have he : (fun q : Z => (KerRealPuncturedKernel933.kappa (z - q) i •
        KerRealE1SymbolBridge924.principal G q) 3) = fun q : Z =>
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 0) q 2 -
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 2) q 0 +
        KerRealPuncturedKernel933.kappa (z - q) i * KerRealE1SymbolBridge924.coordDeriv (fun p => G p 3) q 1 := by
      funext q
      rw [PiLp.smul_apply, principal_apply_three, smul_eq_mul]
      ring
    rw [he]
    exact ((hS 2 0).sub (hS 0 2)).add (hS 1 3)
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Finite-dimensional component criterion on the literal Euclidean fibre, via the
standard basis expansion `v = ∑ k, v k • basisFun k`. -/
theorem integrable_of_coords (f : Z → E)
    (h : ∀ k : Fin 4, Integrable (fun q : Z => f q k) (volume : Measure Z)) :
    Integrable f (volume : Measure Z) := by
  have hf : f = fun q : Z => ∑ k : Fin 4, f q k • EuclideanSpace.basisFun (Fin 4) ℝ k := by
    funext q
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (f q)]
    simp only [EuclideanSpace.basisFun_repr]
  rw [hf]
  exact integrable_finset_sum _ (fun k _ => (h k).smul_const _)

/-- Pointwise expansion of the literal933 totalized kernel contraction (no integral). -/
theorem kernel_apply_eq (t : Z) (v : E) :
    KerRealPuncturedKernel933.kernel t v =
      ∑ i : Fin 3, KerRealPuncturedKernel933.transposeA i
        (KerRealPuncturedKernel933.kappa t i • v) := by
  rw [KerRealPuncturedKernel933.kernel, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ContinuousLinearMap.smul_apply, map_smul]

theorem principal_kernel_integrable
    (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : Z) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.kernel (z-q)
      (KerRealE1SymbolBridge924.principal G q)) (volume : Measure Z) := by
  have he : (fun q : Z => KerRealPuncturedKernel933.kernel (z-q)
      (KerRealE1SymbolBridge924.principal G q)) = fun q : Z =>
      ∑ i : Fin 3, KerRealPuncturedKernel933.transposeA i
        (KerRealPuncturedKernel933.kappa (z - q) i • KerRealE1SymbolBridge924.principal G q) := by
    funext q
    exact kernel_apply_eq (z - q) (KerRealE1SymbolBridge924.principal G q)
  rw [he]
  refine integrable_finset_sum _ (fun i _ => ?_)
  exact (KerRealPuncturedKernel933.transposeA i).integrable_comp
    (integrable_of_coords _ (smul_principal_coord_integrable G hG hGc z i))

end KerRealVectorKernelConvergence952
