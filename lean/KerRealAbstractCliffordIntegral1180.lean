import KerRealAbstractCliffordDerivative1178
import KerRealCompactComponentTests943
import KerRealVectorKernelConvergence952
import KerRealVectorDerivativeTransfer970
/-! # R1 card 6b: the nine integral-layer theorems at every `n` (job kerreal-r1integral6b-1180-fb45b6)
Statements: the record KerRealAbstractCliffordRetypeStatements1178 lines 79-170, theorem `X` renamed `XN1180`
(scripts/make_skeleton.py, then scripts/make_module.py replaces only the placeholder proof bodies). Proofs: the accepted
943/952/970 proofs with `E ↦ EuclideanSpace ℝ (Fin n)`, `dvec ↦ dvecN`, `laplacian ↦ laplacianN`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace KerRealAbstractCliffordIntegral1180

open KerRealAbstractCliffordDerivative1178 (dvecN laplacianN)

/-- [6b-1] 943 `E` (carrier definition, retyped abbrev). -/
abbrev E943 (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- [6b-2] 952 `E` (carrier definition, retyped abbrev). -/
abbrev E952 (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- [6b-3] 943 `component_derivative_tests`. -/
theorem component_derivative_testsN1180 {n : ℕ}
    (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) :
    (∀ b : Fin n,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : KerRealE1SymbolBridge924.Z => G q b) ∧
      HasCompactSupport (fun q : KerRealE1SymbolBridge924.Z => G q b)) ∧
    (∀ (j : Fin 3) (b : Fin n),
      ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : KerRealE1SymbolBridge924.Z =>
          KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) ∧
      HasCompactSupport
        (fun q : KerRealE1SymbolBridge924.Z =>
          KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j)) := by
  constructor
  · intro b
    exact ⟨(EuclideanSpace.proj b : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hG,
      hGc.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) => v b) rfl⟩
  · intro j b
    have he : (fun q : KerRealE1SymbolBridge924.Z =>
          KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) =
        (fun q : KerRealE1SymbolBridge924.Z => dvecN G q j b) := rfl
    rw [he]
    constructor
    · exact (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        (KerRealAbstractCliffordDerivative1178.contDiff_dvecN hG j)
    · have hd : HasCompactSupport (fun q : KerRealE1SymbolBridge924.Z => dvecN G q j) := by
        have he' : (fun q : KerRealE1SymbolBridge924.Z => dvecN G q j) =
            (fun q : KerRealE1SymbolBridge924.Z => fderiv ℝ G q (Pi.single j 1)) :=
          funext (fun q => KerRealAbstractCliffordDerivative1178.dvecN_eq_fderiv
            (hG.differentiable (by simp)) q j)
        rw [he']
        exact hGc.fderiv_apply ℝ (Pi.single j 1)
      exact hd.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) => v b) rfl

/-- [6b-4] 952 `reflected_scalar_integrable`. -/
theorem reflected_scalar_integrableN1180 {n : ℕ}
    (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : KerRealE1SymbolBridge924.Z) (i j : Fin 3) (b : Fin n) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.kappa (z - q) i *
      KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j)
      (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have hD := (component_derivative_testsN1180 G hG hGc).2 j b
  let psi : KerRealE1SymbolBridge924.Z → ℝ := fun t =>
    KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) (z - t) j
  have hpsi : ContDiff ℝ (∞ : WithTop ℕ∞) psi :=
    hD.1.comp (contDiff_const.sub contDiff_id)
  have hpsic : HasCompactSupport psi := hD.2.comp_homeomorph (Homeomorph.subLeft z)
  have h1 := (KerRealFirstTestIntegrability945.newtonian_first_test_integrable i psi
    hpsi hpsic).1
  have h2 := h1.comp_sub_left z
  have he : (fun t : KerRealE1SymbolBridge924.Z =>
        KerRealPuncturedKernel933.kappa (z - t) i * psi (z - t)) =
      (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.kappa (z - q) i *
        KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) := by
    funext t
    simp only [psi, sub_sub_cancel]
  rw [he] at h2
  exact h2

/-- [6b-5] 952 `integrable_of_coords`. -/
theorem integrable_of_coordsN1180 {n : ℕ}
    (f : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (h : ∀ k : Fin n, Integrable (fun q : KerRealE1SymbolBridge924.Z => f q k)
      (volume : Measure KerRealE1SymbolBridge924.Z)) :
    Integrable f (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have hf : f = fun q : KerRealE1SymbolBridge924.Z =>
      ∑ k : Fin n, f q k • EuclideanSpace.basisFun (Fin n) ℝ k := by
    funext q
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (f q)]
    simp only [EuclideanSpace.basisFun_repr]
  rw [hf]
  exact integrable_finset_sum _ (fun k _ => (h k).smul_const _)

/-- [6b-6] 970 `integral_coord`. -/
theorem integral_coordN1180 {n : ℕ} (f : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hf : Integrable f (volume : Measure KerRealE1SymbolBridge924.Z)) (b : Fin n) :
    (∫ q : KerRealE1SymbolBridge924.Z, f q ∂(volume : Measure KerRealE1SymbolBridge924.Z)) b =
      ∫ q : KerRealE1SymbolBridge924.Z, f q b ∂(volume : Measure KerRealE1SymbolBridge924.Z) :=
  ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integral_comp_comm hf).symm

/-- [6b-7] 970 `integral_sum_sum_clm`. -/
theorem integral_sum_sum_clmN1180 {n : ℕ}
    (f : Fin 3 → Fin 3 → KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i j, Integrable (f i j) (volume : Measure KerRealE1SymbolBridge924.Z))
    (L : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∫ q : KerRealE1SymbolBridge924.Z, ∑ i : Fin 3, ∑ j : Fin 3, L i j (f i j q)
        ∂(volume : Measure KerRealE1SymbolBridge924.Z) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        L i j (∫ q : KerRealE1SymbolBridge924.Z, f i j q
          ∂(volume : Measure KerRealE1SymbolBridge924.Z)) := by
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl (fun j _ => (L i j).integral_comp_comm (hf i j))
    · exact fun j _ => (L i j).integrable_comp (hf i j)
  · exact fun i _ => integrable_finset_sum _ (fun j _ => (L i j).integrable_comp (hf i j))

/-- [6b-8] 970 `laplacian_coord`. -/
theorem laplacian_coordN1180 {n : ℕ} (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (q : KerRealE1SymbolBridge924.Z) (a : Fin n) :
    laplacianN G q a =
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p a) q := by
  unfold KerRealAbstractCliffordDerivative1178.laplacianN
    KerRealNewtonianTestIntegrability944.scalarLaplacian
  simp only [Fin.sum_univ_three, PiLp.add_apply]
  rfl

/-- [6b-9] 970 `transfer_ij`. -/
theorem transfer_ijN1180 {n : ℕ} (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : KerRealE1SymbolBridge924.Z) (i j : Fin 3) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
        KerRealPuncturedKernel933.kappa (z - q) i • dvecN G q j)
      (volume : Measure KerRealE1SymbolBridge924.Z) ∧
    Integrable (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.newtonian (z - q) •
      dvecN (fun p => dvecN G p j) q i) (volume : Measure KerRealE1SymbolBridge924.Z) ∧
    (∫ q : KerRealE1SymbolBridge924.Z, KerRealPuncturedKernel933.kappa (z - q) i • dvecN G q j
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) =
      -(∫ q : KerRealE1SymbolBridge924.Z, KerRealPuncturedKernel933.newtonian (z - q) •
        dvecN (fun p => dvecN G p j) q i ∂(volume : Measure KerRealE1SymbolBridge924.Z)) := by
  have hD := (component_derivative_testsN1180 G hG hGc).2 j
  have hN (b : Fin n) := KerRealReflectedFirstTest951.newtonian_first_reflected i
    (fun p => KerRealE1SymbolBridge924.coordDeriv (fun p' => G p' b) p j) (hD b).1 (hD b).2 z
  have h1 : Integrable (fun q : KerRealE1SymbolBridge924.Z =>
        KerRealPuncturedKernel933.kappa (z - q) i • dvecN G q j)
      (volume : Measure KerRealE1SymbolBridge924.Z) :=
    integrable_of_coordsN1180 _
      (fun b => reflected_scalar_integrableN1180 G hG hGc z i j b)
  have h2 : Integrable (fun q : KerRealE1SymbolBridge924.Z =>
        KerRealPuncturedKernel933.newtonian (z - q) • dvecN (fun p => dvecN G p j) q i)
      (volume : Measure KerRealE1SymbolBridge924.Z) :=
    integrable_of_coordsN1180 _ (fun b => (hN b).2.1)
  refine ⟨h1, h2, ?_⟩
  ext b
  rw [PiLp.neg_apply, integral_coordN1180 _ h1, integral_coordN1180 _ h2]
  exact (hN b).2.2

/-- [6b-10] 970 `laplacian_scalar_integrable`. -/
theorem laplacian_scalar_integrableN1180 {n : ℕ}
    (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : KerRealE1SymbolBridge924.Z) (b : Fin n) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.newtonian (z - q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p b) q)
      (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have hD := (component_derivative_testsN1180 G hG hGc).2
  have he : (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.newtonian (z - q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p b) q) =
      fun q : KerRealE1SymbolBridge924.Z => ∑ i : Fin 3, KerRealPuncturedKernel933.newtonian (z - q) *
        KerRealE1SymbolBridge924.coordDeriv
          (fun p => KerRealE1SymbolBridge924.coordDeriv (fun p' => G p' b) p i) q i := by
    funext q
    rw [KerRealNewtonianTestIntegrability944.scalarLaplacian, Finset.mul_sum]
  rw [he]
  exact integrable_finset_sum _ (fun i _ => (KerRealReflectedFirstTest951.newtonian_first_reflected
    i (fun p => KerRealE1SymbolBridge924.coordDeriv (fun p' => G p' b) p i)
    (hD i b).1 (hD i b).2 z).2.1)

/-- [6b-11] 970 `smul_laplacian_coord`. -/
theorem smul_laplacian_coordN1180 {n : ℕ} (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (s : ℝ) (q : KerRealE1SymbolBridge924.Z) (b : Fin n) :
    (s • laplacianN G q) b =
      s * KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => G p b) q := by
  rw [PiLp.smul_apply, laplacian_coordN1180, smul_eq_mul]


end KerRealAbstractCliffordIntegral1180
