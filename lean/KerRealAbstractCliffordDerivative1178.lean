import KerRealE1SymbolBridge924
import KerRealSmoothTestComposition927
import KerRealSuppliedCutoffSource935
import KerRealLocalSystem974
/-! # R1 derivative layer at every field dimension (job kerreal-r1retype6a-1178-73973a)

Re-homed definitions (bodies copied verbatim from the pinned 1175 skeleton
`work/parallel-kw/kerreal-r1scope-1175-8381f6/src/KerRealR1AbstractClifford1175.lean`
:39-40, :43-44, :55-56, :58, :60-61, :64-74, :76-87), spelled with the literal carriers
`EuclideanSpace ℝ (Fin n)` / `EuclideanSpace ℝ (Fin m)` and points `KerRealE1SymbolBridge924.Z`
(no `En`/`Z` abbrev). This module imports no module of the 1175 packet or review.

Proved (card 6a, no sorry): the nine derivative-layer items of accepted 927/935, retyped to every
`n` under the contract substitution rule `E ↦ EuclideanSpace ℝ (Fin n)`, `dvec ↦ dvecN`.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology BigOperators Matrix

namespace KerRealAbstractCliffordDerivative1178

/-- 924 `dvec` retyped to `Fin n` (same literal body). -/
noncomputable def dvecN {n : ℕ} (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (z : KerRealE1SymbolBridge924.Z) (j : Fin 3) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 _).symm (fun k => KerRealE1SymbolBridge924.coordDeriv (fun q => F q k) z j)

/-- The abstract first-order operator `P_α F = ∑ j α j (∂_j F)`. -/
noncomputable def principalA {n m : ℕ}
    (α : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (z : KerRealE1SymbolBridge924.Z) : EuclideanSpace ℝ (Fin m) :=
  ∑ j : Fin 3, α j (dvecN F z j)

/-- 927 `laplacian` retyped to `Fin n`. -/
noncomputable def laplacianN {n : ℕ} (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (z : KerRealE1SymbolBridge924.Z) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin 3, dvecN (fun q => dvecN F q j) z j

noncomputable def localizedA {n : ℕ} (chi : KerRealE1SymbolBridge924.Z → ℝ)
    (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)) :
    KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n) := fun z => chi z • F z

noncomputable def sourceA {n m : ℕ}
    (α : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (chi : KerRealE1SymbolBridge924.Z → ℝ)
    (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)) :
    KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin m) :=
  principalA α (localizedA chi F)

/-- The abstract interior bound (shape of `local_system_bound908`). -/
def LocalSystemBoundA {n m : ℕ}
    (α : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (V : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (K : ℝ),
    0 ≤ K → ContDiffOn ℝ (∞ : WithTop ℕ∞) F (KerRealLocalSystem974.ball908 0 1) →
    AEStronglyMeasurable V (volume.restrict (KerRealLocalSystem974.ball908 0 1)) →
    IntegrableOn (fun z => ‖F z‖^2) (KerRealLocalSystem974.ball908 0 1) volume →
    (∀ z ∈ KerRealLocalSystem974.ball908 0 1, ‖V z‖ ≤ K) →
    (∀ z ∈ KerRealLocalSystem974.ball908 0 1, principalA α F z + V z (F z) = 0) →
    ∀ z ∈ KerRealLocalSystem974.ball908 0 (1/2),
      ‖F z‖ ≤ C * (1+K)^2 * Real.sqrt (∫ q in KerRealLocalSystem974.ball908 0 1, ‖F q‖^2)

/-- The literal type of `KerRealLocalSystem974.local_system_bound908`. -/
def Sector3Target : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : KerRealLocalSystem974.SpatialPoint → KerRealLocalSystem974.Four908)
    (V : KerRealLocalSystem974.SpatialPoint → KerRealLocalSystem974.Four908 →L[ℝ]
      KerRealLocalSystem974.Four908) (K : ℝ),
    0 ≤ K → ContDiffOn ℝ (∞ : WithTop ℕ∞) F (KerRealLocalSystem974.ball908 0 1) →
    AEStronglyMeasurable V (volume.restrict (KerRealLocalSystem974.ball908 0 1)) →
    IntegrableOn (fun z => ‖F z‖^2) (KerRealLocalSystem974.ball908 0 1) volume →
    (∀ z ∈ KerRealLocalSystem974.ball908 0 1, ‖V z‖ ≤ K) →
    (∀ z ∈ KerRealLocalSystem974.ball908 0 1,
      KerRealLocalSystem974.principal908 F z + V z (F z) = 0) →
    ∀ z ∈ KerRealLocalSystem974.ball908 0 (1/2),
      ‖F z‖ ≤ C * (1+K)^2 * Real.sqrt (∫ q in KerRealLocalSystem974.ball908 0 1, ‖F q‖^2)

/-! ## Card 6a: the derivative layer at every `n` (ports of accepted 927/935 proofs) -/

/-- 927 `dvec_of_hasFDerivAt` at `Fin n`: the literal componentwise coordinate derivative is a
directional Fréchet derivative. -/
theorem dvecN_of_hasFDerivAt {n : ℕ} {F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)}
    {F' : KerRealE1SymbolBridge924.Z →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : KerRealE1SymbolBridge924.Z}
    (hF : HasFDerivAt F F' z) (j : Fin 3) :
    dvecN F z j = F' (Pi.single j 1) := by
  ext k
  change deriv (fun s => F (Function.update z j s) k) (z j) = (F' (Pi.single j 1)) k
  have hp := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp z hF
  have hl := hp.comp_hasDerivAt_of_eq (z j) (hasDerivAt_update z j (z j))
    (by simp)
  exact hl.deriv

/-- 927 `dvec_eq_fderiv` at `Fin n`. -/
theorem dvecN_eq_fderiv {n : ℕ} {F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)}
    (hF : Differentiable ℝ F) (z : KerRealE1SymbolBridge924.Z) (j : Fin 3) :
    dvecN F z j = fderiv ℝ F z (Pi.single j 1) :=
  dvecN_of_hasFDerivAt (hF z).hasFDerivAt j

/-- 927 `contDiff_dvec` at `Fin n`. -/
theorem contDiff_dvecN {n : ℕ} {F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (j : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => dvecN F q j) := by
  have he : (fun q => dvecN F q j) = (fun q => fderiv ℝ F q (Pi.single j 1)) :=
    funext (fun q => dvecN_eq_fderiv (hF.differentiable (by simp)) q j)
  rw [he]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- 927 `dvec_dvec_eq` at `Fin n`. -/
theorem dvecN_dvecN_eq {n : ℕ} {F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (z : KerRealE1SymbolBridge924.Z) (i j : Fin 3) :
    dvecN (fun q => dvecN F q j) z i =
      fderiv ℝ (fderiv ℝ F) z (Pi.single i 1) (Pi.single j 1) := by
  have he : (fun q => dvecN F q j) = (fun q => fderiv ℝ F q (Pi.single j 1)) :=
    funext (fun q => dvecN_eq_fderiv (hF.differentiable (by simp)) q j)
  rw [he]
  have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have ha := hd.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) z)
  simpa using dvecN_of_hasFDerivAt ha i

/-- 927 `dvec_comm` at `Fin n`: symmetry of the literal second coordinate derivatives. -/
theorem dvecN_comm {n : ℕ} {F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (z : KerRealE1SymbolBridge924.Z) (i j : Fin 3) :
    dvecN (fun q => dvecN F q j) z i = dvecN (fun q => dvecN F q i) z j := by
  rw [dvecN_dvecN_eq hF, dvecN_dvecN_eq hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)).eq _ _

/-- Rectangular form of 927 `matrix_action_mul` (the general reading; port item P2). -/
theorem matrixRect_action_mul {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  ext k
  change ((M * N) *ᵥ (fun r => v r)) k = (M *ᵥ (N *ᵥ (fun r => v r))) k
  rw [Matrix.mulVec_mulVec]

/-- 927 `matrix_action_mul` at `Fin n` (literal reading `Mat = Matrix (Fin 4) (Fin 4) ℝ ↦
Matrix (Fin n) (Fin n) ℝ`). -/
theorem matrixN_action_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) :=
  matrixRect_action_mul M N v

/-- 935 `line_deriv` at `Fin n`. -/
theorem lineN_deriv {n : ℕ} (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (z : KerRealE1SymbolBridge924.Z) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun s => F (Function.update z j s))
      (fderiv ℝ F z (Pi.single j 1)) (z j) := by
  have hf : HasFDerivAt F (fderiv ℝ F z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hF.hasFDerivAt
  have h := hf.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
  simpa only [Function.update_eq_self] using h

/-- 935 `dvec_of_line` at `Fin n`. -/
theorem dvecN_of_line {n : ℕ} (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (z : KerRealE1SymbolBridge924.Z) (j : Fin 3) (v : EuclideanSpace ℝ (Fin n))
    (hv : HasDerivAt (fun s => F (Function.update z j s)) v (z j)) :
    dvecN F z j = v := by
  ext k
  exact ((EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt (z j) hv).deriv

/-- 935 `dvec_eq_fderiv` at `Fin n` (pointwise differentiability). -/
theorem dvecN_eq_fderivAt {n : ℕ} (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (z : KerRealE1SymbolBridge924.Z) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    dvecN F z j = fderiv ℝ F z (Pi.single j 1) :=
  dvecN_of_line F z j _ (lineN_deriv F z j hF)

end KerRealAbstractCliffordDerivative1178
