/-
Packet 038, parent assembly: the finite one-sixth certificate, reduced to ONE named operator gap.

The written route of `work/auto-kw-angular-028/ANALYSIS.md` §5 proves the universal bound by
*simultaneous* diagonalisation of the commuting symmetric pair `(M², B)`, restricting `spec M²`
to the three roots `{1, μ₋, μ₊}` of the annihilating cubic and then checking a scalar inequality
on each root.  The pinned Mathlib supplies the spectral theorem for ONE symmetric operator
(`LinearMap.IsSymmetric.direct_sum_isInternal`, `eigenvectorBasis`) but no simultaneous
diagonalisation of a commuting pair, so that route needs new general infrastructure.

This file records a strictly cheaper reduction, proved here in full:

  the three-point scalar check can be replaced by a HALF-LINE scalar check `m ≥ μ₋`,

so the only operator input still needed beyond the accepted algebra is the ONE-SIDED spectral
bound `‖M n z‖² ≥ μ₋ ‖z‖²` — a statement about the single symmetric operator `M n`, for which
the pinned Mathlib spectral API is adequate.  `B` never has to be diagonalised at all: it enters
only through `‖B n z‖² = s ‖M n z‖²` and Cauchy–Schwarz.

Contents:
* `scalar_hom`      : the half-line scalar certificate, homogeneous, square-root-free core.
* `residual_identity` : the exact SOS identity behind it (checked over ℚ before formalising).
* `sixth_of_lowerBound` : the actual-fiber target from exactly two hypotheses, neither of which
  is the target or a PSD/spectral predicate about `B`.

`sixth_of_lowerBound` is an INTERMEDIATE lemma, not the packet capstone: its hypothesis `hLow`
is still open.  It is recorded with literal binders so the remaining obligation is unambiguous.
-/
import FiniteSixthInterface038

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFinite038

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The exact SOS identity -/

/-- **The residual identity.**  With `x = (9 - t²)/8` (i.e. `t² = 9 - 8x`), the squared form of
the one-sixth inequality is an explicit sum of three nonnegative pieces.  Checked as an exact
identity over `ℚ` before formalisation; here it is a `ring` fact after eliminating `x`. -/
theorem residual_identity (t a c : ℝ) :
    (a + (9 - t ^ 2) / 8 / 6 * c) ^ 2 - (1 - (9 - t ^ 2) / 8) * a * c
      = ((t - 3) ^ 2 * (49 * t ^ 2 - 90 * t + 57)) / 2304 * c ^ 2
        + (a - (t - 1) ^ 2 * c / 4) ^ 2
        + (a - (t - 1) ^ 2 * c / 4) * c * (t ^ 2 - 3 * t + 3) / 3 := by
  ring

/-- The first SOS block is nonnegative: `49t² − 90t + 57` has discriminant `−3072 < 0`. -/
theorem block_one_nonneg (t : ℝ) : 0 ≤ (t - 3) ^ 2 * (49 * t ^ 2 - 90 * t + 57) := by
  have h : 0 < 49 * t ^ 2 - 90 * t + 57 := by nlinarith [sq_nonneg (49 * t - 45)]
  exact mul_nonneg (sq_nonneg _) h.le

/-- The third SOS block's multiplier is positive: `t² − 3t + 3` has discriminant `−3 < 0`. -/
theorem block_three_pos (t : ℝ) : 0 < t ^ 2 - 3 * t + 3 := by
  nlinarith [sq_nonneg (2 * t - 3)]

/-! ## 2. The half-line scalar certificate -/

/-- **The half-line scalar certificate.**  For `0 ≤ x ≤ 1`, `t ≥ 0` with `t² = 9 − 8x`, and any
`a, c ≥ 0` with `a ≥ ((t−1)/2)² c`, one has `√((1−x) a c) ≤ a + (x/6) c`.

This is the packet's route simplification: the reviewed written proof checks the inequality at
the three eigenvalues `1, ((t∓1)/2)²`; this version holds on the whole half-line `a/c ≥ μ₋`, so
only the ONE-SIDED bound `M² ⪰ μ₋` is needed downstream, never the full spectrum. -/
theorem scalar_hom (x t a c : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 ≤ t)
    (ht : t ^ 2 = 9 - 8 * x) (hc : 0 ≤ c) (ha : (t - 1) ^ 2 / 4 * c ≤ a) :
    Real.sqrt ((1 - x) * a * c) ≤ a + x / 6 * c := by
  have hxt : x = (9 - t ^ 2) / 8 := by linarith
  subst hxt
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hb : 0 ≤ a + (9 - t ^ 2) / 8 / 6 * c := by
    have : 0 ≤ (9 - t ^ 2) / 8 := by linarith
    have := mul_nonneg (by linarith : (0:ℝ) ≤ (9 - t ^ 2) / 8 / 6) hc
    linarith
  have hd : 0 ≤ a - (t - 1) ^ 2 * c / 4 := by nlinarith
  have h1 : 0 ≤ ((t - 3) ^ 2 * (49 * t ^ 2 - 90 * t + 57)) / 2304 * c ^ 2 :=
    mul_nonneg (by have := block_one_nonneg t; linarith) (sq_nonneg c)
  have h3 : 0 ≤ (a - (t - 1) ^ 2 * c / 4) * c * (t ^ 2 - 3 * t + 3) / 3 := by
    have := (block_three_pos t).le
    have h := mul_nonneg (mul_nonneg hd hc) this
    linarith
  have key : (1 - (9 - t ^ 2) / 8) * a * c ≤ (a + (9 - t ^ 2) / 8 / 6 * c) ^ 2 := by
    have := residual_identity t a c
    have h2 := sq_nonneg (a - (t - 1) ^ 2 * c / 4)
    linarith
  calc Real.sqrt ((1 - (9 - t ^ 2) / 8) * a * c)
      ≤ Real.sqrt ((a + (9 - t ^ 2) / 8 / 6 * c) ^ 2) := Real.sqrt_le_sqrt key
    _ = a + (9 - t ^ 2) / 8 / 6 * c := Real.sqrt_sq hb

/-! ## 3. The actual-fiber assembly from two named ingredients -/

/-- The value of `μ₋` as a function of the height, in the form used below. -/
noncomputable def muMinus (h : ℝ) : ℝ := (Real.sqrt (9 - 8 * h ^ 2) - 1) ^ 2 / 4

/-- **The actual fiber bound from exactly two ingredients.**

`hBnorm` is the accepted-algebra consequence `‖B n z‖² = s ‖M n z‖²` (helper-lane target,
from `A² = −s` and `AM = −MA`).  `hLow` is the ONE remaining operator gap: a lower bound on
the single symmetric operator `M n`.  Neither hypothesis is the conclusion, and neither is a
positivity/PSD predicate about the composite `B`. -/
theorem sixth_of_lowerBound (n : E3) (hn : ‖n‖ = 1)
    (hBnorm : ∀ z : ValueVec, ‖Bop n z‖ ^ 2 = sPar n * ‖M n z‖ ^ 2)
    (hLow : ∀ z : ValueVec, muMinus (n 2) * ‖z‖ ^ 2 ≤ ‖M n z‖ ^ 2) :
    ∀ z : ValueVec, 0 ≤ Qfib n z + n 2 ^ 2 / 6 * ‖z‖ ^ 2 := by
  intro z
  have hnorm := norm_sq_E3 n
  rw [hn] at hnorm
  have hx0 : (0:ℝ) ≤ n 2 ^ 2 := sq_nonneg _
  have hx1 : n 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have hrad : (0:ℝ) ≤ 9 - 8 * n 2 ^ 2 := by linarith
  set t : ℝ := Real.sqrt (9 - 8 * n 2 ^ 2) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t ^ 2 = 9 - 8 * n 2 ^ 2 := Real.sq_sqrt hrad
  have hs : sPar n = 1 - n 2 ^ 2 := sPar_eq n hn
  -- the two norms
  have hBn : ‖Bop n z‖ ^ 2 = (1 - n 2 ^ 2) * ‖M n z‖ ^ 2 := by rw [hBnorm z, hs]
  have hprod : (‖z‖ * ‖Bop n z‖) ^ 2 = (1 - n 2 ^ 2) * ‖M n z‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [mul_pow, hBn]; ring
  have hsqrt : Real.sqrt ((1 - n 2 ^ 2) * ‖M n z‖ ^ 2 * ‖z‖ ^ 2) = ‖z‖ * ‖Bop n z‖ := by
    rw [← hprod, Real.sqrt_sq (by positivity)]
  -- the scalar certificate on the half line
  have hscal : Real.sqrt ((1 - n 2 ^ 2) * ‖M n z‖ ^ 2 * ‖z‖ ^ 2)
      ≤ ‖M n z‖ ^ 2 + n 2 ^ 2 / 6 * ‖z‖ ^ 2 := by
    refine scalar_hom (n 2 ^ 2) t (‖M n z‖ ^ 2) (‖z‖ ^ 2) hx0 hx1 ht0 ht (sq_nonneg _) ?_
    have := hLow z
    simpa [muMinus, htdef] using this
  -- Cauchy-Schwarz
  have hcs : ⟪z, Bop n z⟫_ℝ ≤ ‖z‖ * ‖Bop n z‖ := real_inner_le_norm z _
  have hQ := Qfib_eq n z
  rw [hsqrt] at hscal
  linarith

end KWFinite038
