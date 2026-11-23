import KerRealVectorKernelConvergence952
import KerRealReflectedFirstTest951
import KerRealCompactComponentTests943
import KerRealSmoothTestComposition927
import KerRealNewtonianTestIntegrability944
import KerRealFixedCutoffs934
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealVectorDerivativeTransfer970
open KerRealE1SymbolBridge924 (Z E coordDeriv dvec principal)

/-- Euclidean coordinate projection commutes with the Bochner integral. -/
theorem integral_coord (f : Z → E) (hf : Integrable f (volume : Measure Z)) (b : Fin 4) :
    (∫ q : Z, f q ∂(volume : Measure Z)) b = ∫ q : Z, f q b ∂(volume : Measure Z) :=
  ((EuclideanSpace.proj b : E →L[ℝ] ℝ).integral_comp_comm hf).symm

/-- A finite double sum of continuous linear images of integrable fields. -/
theorem integral_sum_sum_clm (f : Fin 3 → Fin 3 → Z → E)
    (hf : ∀ i j, Integrable (f i j) (volume : Measure Z))
    (L : Fin 3 → Fin 3 → E →L[ℝ] E) :
    ∫ q : Z, ∑ i : Fin 3, ∑ j : Fin 3, L i j (f i j q) ∂(volume : Measure Z) =
      ∑ i : Fin 3, ∑ j : Fin 3, L i j (∫ q : Z, f i j q ∂(volume : Measure Z)) := by
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl (fun j _ => (L i j).integral_comp_comm (hf i j))
    · exact fun j _ => (L i j).integrable_comp (hf i j)
  · exact fun i _ => integrable_finset_sum _ (fun j _ => (L i j).integrable_comp (hf i j))

/-- Pointwise: the literal933 transposed kernel applied to the literal924 principal part,
written as the finite `A_iᵀ A_j` array acting on `kappa_i • D_j G`. -/
theorem kernel_principal_expand (G : Z → E) (t q : Z) :
    KerRealPuncturedKernel933.kernel t (principal G q) =
      ∑ i : Fin 3, ∑ j : Fin 3, ((KerRealPuncturedKernel933.transposeA i).comp
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap)
          (KerRealPuncturedKernel933.kappa t i • dvec G q j) := by
  rw [KerRealVectorKernelConvergence952.kernel_apply_eq,
    KerRealE1SymbolBridge924.principal_bridge]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ContinuousLinearMap.comp_apply, map_smul (Matrix.toEuclideanLin
    (KerRealE1Clifford922.A j)).toContinuousLinearMap]
  rfl

/-- Pointwise: the accepted927 Clifford contraction of the symmetric second jet. -/
theorem smul_laplacian_expand (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (s : ℝ) (q : Z) :
    s • KerRealSmoothTestComposition927.laplacian G q =
      ∑ i : Fin 3, ∑ j : Fin 3, ((KerRealPuncturedKernel933.transposeA i).comp
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap)
          (s • dvec (fun p => dvec G p j) q i) := by
  have h := KerRealSmoothTestComposition927.clifford_contract
    (fun i j => dvec (fun p => dvec G p j) q i)
    (fun i j => KerRealSmoothTestComposition927.dvec_comm hG q i j)
  beta_reduce at h
  unfold KerRealSmoothTestComposition927.laplacian
  rw [← h, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ContinuousLinearMap.comp_apply, map_smul, map_smul]
  rfl

/-- The coordinate of the literal927 vector Laplacian is the literal944 scalar Laplacian. -/
theorem laplacian_coord (G : Z → E) (q : Z) (a : Fin 4) :
    KerRealSmoothTestComposition927.laplacian G q a =
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p a) q := by
  unfold KerRealSmoothTestComposition927.laplacian
    KerRealNewtonianTestIntegrability944.scalarLaplacian
  simp only [Fin.sum_univ_three, PiLp.add_apply]
  rfl

/-- One reflected first-derivative transfer, for every `(i, j)`: accepted951 at the actual
accepted943 test `D_j G_b`, derivative index `i`, coordinatewise. -/
theorem transfer_ij (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : Z) (i j : Fin 3) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.kappa (z - q) i • dvec G q j)
      (volume : Measure Z) ∧
    Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian (z - q) •
      dvec (fun p => dvec G p j) q i) (volume : Measure Z) ∧
    (∫ q : Z, KerRealPuncturedKernel933.kappa (z - q) i • dvec G q j
      ∂(volume : Measure Z)) =
      -(∫ q : Z, KerRealPuncturedKernel933.newtonian (z - q) •
        dvec (fun p => dvec G p j) q i ∂(volume : Measure Z)) := by
  have hD := (KerRealCompactComponentTests943.component_derivative_tests G hG hGc).2 j
  have hN (b : Fin 4) := KerRealReflectedFirstTest951.newtonian_first_reflected i
    (fun p => coordDeriv (fun p' => G p' b) p j) (hD b).1 (hD b).2 z
  have h1 : Integrable (fun q : Z => KerRealPuncturedKernel933.kappa (z - q) i • dvec G q j)
      (volume : Measure Z) :=
    KerRealVectorKernelConvergence952.integrable_of_coords _
      (fun b => KerRealVectorKernelConvergence952.reflected_scalar_integrable G hG hGc z i j b)
  have h2 : Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian (z - q) •
      dvec (fun p => dvec G p j) q i) (volume : Measure Z) :=
    KerRealVectorKernelConvergence952.integrable_of_coords _ (fun b => (hN b).2.1)
  refine ⟨h1, h2, ?_⟩
  ext b
  rw [PiLp.neg_apply, integral_coord _ h1, integral_coord _ h2]
  exact (hN b).2.2

/-- Scalar second-derivative integrability, from accepted951's second clause. -/
theorem laplacian_scalar_integrable (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : Z) (b : Fin 4) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian (z - q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p b) q)
      (volume : Measure Z) := by
  have hD := (KerRealCompactComponentTests943.component_derivative_tests G hG hGc).2
  have he : (fun q : Z => KerRealPuncturedKernel933.newtonian (z - q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p b) q) =
      fun q : Z => ∑ i : Fin 3, KerRealPuncturedKernel933.newtonian (z - q) *
        coordDeriv (fun p => coordDeriv (fun p' => G p' b) p i) q i := by
    funext q
    rw [KerRealNewtonianTestIntegrability944.scalarLaplacian, Finset.mul_sum]
  rw [he]
  exact integrable_finset_sum _ (fun i _ => (KerRealReflectedFirstTest951.newtonian_first_reflected
    i (fun p => coordDeriv (fun p' => G p' b) p i) (hD i b).1 (hD i b).2 z).2.1)

theorem smul_laplacian_coord (G : Z → E) (s : ℝ) (q : Z) (b : Fin 4) :
    (s • KerRealSmoothTestComposition927.laplacian G q) b =
      s * KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p b) q := by
  rw [PiLp.smul_apply, laplacian_coord, smul_eq_mul]

/-- Vector form of Written928 equations (9)-(11). -/
theorem vector_transfer (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : Z) :
    (∫ q : Z, KerRealPuncturedKernel933.kernel (z - q) (principal G q)
      ∂(volume : Measure Z)) =
      -(∫ q : Z, KerRealPuncturedKernel933.newtonian (z - q) •
        KerRealSmoothTestComposition927.laplacian G q ∂(volume : Measure Z)) := by
  have e1 : (fun q : Z => KerRealPuncturedKernel933.kernel (z - q) (principal G q)) =
      fun q : Z => ∑ i : Fin 3, ∑ j : Fin 3, ((KerRealPuncturedKernel933.transposeA i).comp
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap)
          (KerRealPuncturedKernel933.kappa (z - q) i • dvec G q j) :=
    funext (fun q => kernel_principal_expand G (z - q) q)
  have e2 : (fun q : Z => KerRealPuncturedKernel933.newtonian (z - q) •
      KerRealSmoothTestComposition927.laplacian G q) =
      fun q : Z => ∑ i : Fin 3, ∑ j : Fin 3, ((KerRealPuncturedKernel933.transposeA i).comp
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap)
          (KerRealPuncturedKernel933.newtonian (z - q) • dvec (fun p => dvec G p j) q i) :=
    funext (fun q => smul_laplacian_expand G hG _ q)
  rw [e1, e2,
    integral_sum_sum_clm (fun i j q => KerRealPuncturedKernel933.kappa (z - q) i • dvec G q j)
      (fun i j => (transfer_ij G hG hGc z i j).1)
      (fun i j => (KerRealPuncturedKernel933.transposeA i).comp
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap),
    integral_sum_sum_clm (fun i j q => KerRealPuncturedKernel933.newtonian (z - q) •
        dvec (fun p => dvec G p j) q i)
      (fun i j => (transfer_ij G hG hGc z i j).2.1)
      (fun i j => (KerRealPuncturedKernel933.transposeA i).comp
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap)]
  simp only [(transfer_ij G hG hGc z _ _).2.2, map_neg, Finset.sum_neg_distrib]

theorem compact_smooth_convolution_laplacian
    (G : KerRealE1SymbolBridge924.Z → KerRealE1SymbolBridge924.E)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) (a : Fin 4) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
      KerRealPuncturedKernel933.newtonian (z-q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p a) q)
      (volume : Measure KerRealE1SymbolBridge924.Z) ∧
    (∫ q : KerRealE1SymbolBridge924.Z,
      KerRealPuncturedKernel933.kernel (z-q) (KerRealE1SymbolBridge924.principal G q)
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) a =
    -(∫ q : KerRealE1SymbolBridge924.Z,
      KerRealPuncturedKernel933.newtonian (z-q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p a) q
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) := by
  refine ⟨laplacian_scalar_integrable G hG hGc z a, ?_⟩
  have hL : Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian (z - q) •
      KerRealSmoothTestComposition927.laplacian G q) (volume : Measure Z) :=
    KerRealVectorKernelConvergence952.integrable_of_coords _ (fun b => by
      simp only [smul_laplacian_coord]
      exact laplacian_scalar_integrable G hG hGc z b)
  rw [vector_transfer G hG hGc z, PiLp.neg_apply, integral_coord _ hL a]
  simp only [smul_laplacian_coord]
end KerRealVectorDerivativeTransfer970
