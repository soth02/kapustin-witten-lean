/-
Packet 040, Helper A.

The EXPLICITLY CONDITIONAL bridge from the quadratic remainder identity (D1) of the
work-order contract to the exact `hLow` input of
`KWFinite038.sixthTarget_of_spectralLowerBound`:

    hLow : ∀ z, muMinus (n 2) * ‖z‖² ≤ ‖M n z‖² .

Nothing here is spectral theory.  Writing `s = sPar n`, `c = (1+4s)/2`, `r = √(1+8s)/2`,
the hypothesis `hquad` says the self-adjoint operator `S = M n ∘ M n` satisfies

    S² − 2c S + 4s² = −2s(1−s)(1 − Th),

so for `y := S z − c • z` one gets, by pairing with `z` and using `S` self-adjoint,

    ‖y‖² = (c² − 4s²)‖z‖² − 2s(1−s)⟪z − Th z, z⟫ = r²‖z‖² − 2s(1−s)⟪z − Th z, z⟫ ≤ r²‖z‖²,

because `Th` is an involutive self-adjoint map, so `⟪z − Th z, z⟫ = ‖z − Th z‖²/2 ≥ 0`.
Cauchy–Schwarz then gives `‖M n z‖² = ⟪S z, z⟫ = c‖z‖² + ⟪y, z⟫ ≥ (c − r)‖z‖²`, and
`c − r = muMinus (n 2)` on the unit sphere.

`Th` is a bound operator variable; NO packet-040 parent file is imported.
-/
import FiniteSixthAssembly038
import SingularCubic038
import MSquareStructure039

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWNorm040A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The scalar-parameter form of the bound -/

/-- **The whole analytic content**, with the scalar `s` free.

For a self-adjoint involution `Th` and a real `s ∈ [0,1]`, the quadratic remainder identity
for `M n ∘ M n` at the single vector `z` forces the lower bound
`((1+4s)/2 − √(1+8s)/2) ‖z‖² ≤ ‖M n z‖²`. -/
theorem hLow_aux
    (Th : ValueVec → ValueVec)
    (hTsym : ∀ x y : ValueVec, ⟪Th x, y⟫_ℝ = ⟪x, Th y⟫_ℝ)
    (hTinv : ∀ x : ValueVec, Th (Th x) = x)
    (n : E3) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (z : ValueVec)
    (hq : M n (M n (M n (M n z))) - (1 + 4 * s) • M n (M n z) + (4 * s ^ 2) • z
        = (-(2 * s * (1 - s))) • (z - Th z)) :
    ((1 + 4 * s) / 2 - Real.sqrt (1 + 8 * s) / 2) * ‖z‖ ^ 2 ≤ ‖M n z‖ ^ 2 := by
  have hsym := KWSingular035B.inner_M_symm n
  -- (5) the remainder pairing is nonnegative because `Th` is a self-adjoint involution
  have hq2 : (0 : ℝ) ≤ ‖z‖ ^ 2 - ⟪Th z, z⟫_ℝ := by
    have e1 : ⟪Th z, z⟫_ℝ = ⟪z, Th z⟫_ℝ := hTsym z z
    have e2 : ⟪Th z, Th z⟫_ℝ = ⟪z, z⟫_ℝ := by rw [hTsym z (Th z), hTinv z]
    have e3 : ⟪z, z⟫_ℝ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
    have h2 : (0 : ℝ) ≤ ⟪z - Th z, z - Th z⟫_ℝ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right] at h2
    linarith
  -- (2) the two self-adjointness collapses
  have hA : ⟪M n (M n z), z⟫_ℝ = ‖M n z‖ ^ 2 := by
    rw [hsym (M n z) z, real_inner_self_eq_norm_sq]
  have hB : ⟪M n (M n (M n (M n z))), z⟫_ℝ = ‖M n (M n z)‖ ^ 2 := by
    rw [hsym (M n (M n (M n z))) z, hsym (M n (M n z)) (M n z), real_inner_self_eq_norm_sq]
  -- (4) pair the quadratic identity with `z`
  have h4 := congrArg (fun w : ValueVec => ⟪w, z⟫_ℝ) hq
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h4
  rw [hA, hB] at h4
  -- (3)+(6) the shifted vector
  set y : ValueVec := M n (M n z) - ((1 + 4 * s) / 2) • z with hydef
  have hcomm : ⟪z, M n (M n z)⟫_ℝ = ⟪M n (M n z), z⟫_ℝ := real_inner_comm _ _
  have hyn : ‖y‖ ^ 2
      = (1 + 8 * s) / 4 * ‖z‖ ^ 2 - 2 * s * (1 - s) * (‖z‖ ^ 2 - ⟪Th z, z⟫_ℝ) := by
    have hexp : ‖y‖ ^ 2
        = ‖M n (M n z)‖ ^ 2 - 2 * ((1 + 4 * s) / 2) * ⟪M n (M n z), z⟫_ℝ
          + ((1 + 4 * s) / 2) ^ 2 * ‖z‖ ^ 2 := by
      have e0 : ⟪M n (M n z), M n (M n z)⟫_ℝ = ‖M n (M n z)‖ ^ 2 := real_inner_self_eq_norm_sq _
      have e1 : ⟪z, z⟫_ℝ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
      rw [← real_inner_self_eq_norm_sq, hydef]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hcomm, e0, e1]
      ring
    rw [hexp, hA]
    linear_combination h4
  have hyle : ‖y‖ ^ 2 ≤ (1 + 8 * s) / 4 * ‖z‖ ^ 2 := by
    have hpos : 0 ≤ 2 * s * (1 - s) * (‖z‖ ^ 2 - ⟪Th z, z⟫_ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hq2
    rw [hyn]; linarith
  -- take square roots
  have ht0 : (0 : ℝ) ≤ 1 + 8 * s := by linarith
  have ht2 : Real.sqrt (1 + 8 * s) ^ 2 = 1 + 8 * s := Real.sq_sqrt ht0
  have hyle2 : ‖y‖ ≤ Real.sqrt (1 + 8 * s) / 2 * ‖z‖ := by
    have h1 : ‖y‖ ^ 2 ≤ (Real.sqrt (1 + 8 * s) / 2 * ‖z‖) ^ 2 := by
      have : (Real.sqrt (1 + 8 * s) / 2 * ‖z‖) ^ 2 = (1 + 8 * s) / 4 * ‖z‖ ^ 2 := by
        rw [mul_pow, div_pow, ht2]; ring
      rw [this]; exact hyle
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
  -- (7) Cauchy–Schwarz finish
  have hsplit : ⟪M n (M n z), z⟫_ℝ = ⟪y, z⟫_ℝ + ((1 + 4 * s) / 2) * ‖z‖ ^ 2 := by
    rw [hydef]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hinner : -(‖y‖ * ‖z‖) ≤ ⟪y, z⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm y z)).1
  have hfin : ‖y‖ * ‖z‖ ≤ Real.sqrt (1 + 8 * s) / 2 * ‖z‖ ^ 2 :=
    calc ‖y‖ * ‖z‖ ≤ (Real.sqrt (1 + 8 * s) / 2 * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hyle2 (norm_nonneg z)
      _ = Real.sqrt (1 + 8 * s) / 2 * ‖z‖ ^ 2 := by ring
  have hexpand : ((1 + 4 * s) / 2 - Real.sqrt (1 + 8 * s) / 2) * ‖z‖ ^ 2
      = (1 + 4 * s) / 2 * ‖z‖ ^ 2 - Real.sqrt (1 + 8 * s) / 2 * ‖z‖ ^ 2 := by ring
  rw [← hA, hsplit, hexpand]
  linarith

/-! ## 2. The frozen conditional interface -/

/-- **Helper A's deliverable.**  The quadratic remainder identity (D1), together with
self-adjointness and involutivity of the block reflection `Th`, yields the exact `hLow`
hypothesis of `KWFinite038.sixthTarget_of_spectralLowerBound`. -/
theorem hLow_of_quadRemainder
    (Th : ValueVec → ValueVec)
    (hTsym : ∀ x y : ValueVec, ⟪Th x, y⟫_ℝ = ⟪x, Th y⟫_ℝ)
    (hTinv : ∀ x : ValueVec, Th (Th x) = x)
    (hquad : ∀ (n : E3) (x : ValueVec),
        M n (M n (M n (M n x))) - (1 + 4 * KWCubic038A.sPar n) • M n (M n x)
          + (4 * KWCubic038A.sPar n ^ 2) • x
        = (-(2 * KWCubic038A.sPar n * (1 - KWCubic038A.sPar n))) • (x - Th x))
    (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    KWFinite038.muMinus (n 2) * ‖z‖ ^ 2 ≤ ‖M n z‖ ^ 2 := by
  have hspar : KWCubic038A.sPar n = KWFinite038.sPar n := rfl
  have hs0 : (0 : ℝ) ≤ KWCubic038A.sPar n := by rw [hspar]; exact KWFinite038.sPar_nonneg n
  have hs1 : KWCubic038A.sPar n ≤ 1 := by rw [hspar]; exact KWFinite038.sPar_le_one n hn
  have hsEq : KWCubic038A.sPar n = 1 - n 2 ^ 2 := by
    rw [hspar]; exact KWFinite038.sPar_eq n hn
  have hmu : KWFinite038.muMinus (n 2)
      = (1 + 4 * KWCubic038A.sPar n) / 2 - Real.sqrt (1 + 8 * KWCubic038A.sPar n) / 2 := by
    have harg : (9 : ℝ) - 8 * n 2 ^ 2 = 1 + 8 * KWCubic038A.sPar n := by rw [hsEq]; ring
    have ht2 : Real.sqrt (1 + 8 * KWCubic038A.sPar n) ^ 2 = 1 + 8 * KWCubic038A.sPar n :=
      Real.sq_sqrt (by linarith)
    simp only [KWFinite038.muMinus]
    rw [harg]
    linear_combination ht2 / 4
  rw [hmu]
  exact hLow_aux Th hTsym hTinv n (KWCubic038A.sPar n) hs0 hs1 z (hquad n z)

/-! ## 3. Consumer check -/

/-- **The conditional lands exactly on the packet-038 capstone.**  Given the quadratic
remainder identity (D1) for all `n` and `x`, together with self-adjointness and
involutivity of `Th`, the whole `KWFinite038.SixthTarget` follows: no spectral, PSD or
`hLow` premise survives.  This is a typechecking receipt for the interface, not new
mathematics. -/
theorem sixthTarget_of_quadRemainder
    (Th : ValueVec → ValueVec)
    (hTsym : ∀ x y : ValueVec, ⟪Th x, y⟫_ℝ = ⟪x, Th y⟫_ℝ)
    (hTinv : ∀ x : ValueVec, Th (Th x) = x)
    (hquad : ∀ (n : E3) (x : ValueVec),
        M n (M n (M n (M n x))) - (1 + 4 * KWCubic038A.sPar n) • M n (M n x)
          + (4 * KWCubic038A.sPar n ^ 2) • x
        = (-(2 * KWCubic038A.sPar n * (1 - KWCubic038A.sPar n))) • (x - Th x)) :
    KWFinite038.SixthTarget :=
  KWFinite038.sixthTarget_of_spectralLowerBound
    (fun n hn z => hLow_of_quadRemainder Th hTsym hTinv hquad n hn z)

end KWNorm040A

#print axioms KWNorm040A.hLow_aux
#print axioms KWNorm040A.hLow_of_quadRemainder
#print axioms KWNorm040A.sixthTarget_of_quadRemainder
