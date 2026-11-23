import Density441
import Constants441
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
noncomputable section
namespace KWNamed454
open KWEnergyStepC3PT392Bridge416 KWEnergyStepC3PtDiff402 KWEnergyStepC3AK083N361
open KWCoordinateLaplacian

noncomputable def enorm (q : Point) : ℝ := Real.sqrt (q.1^2 + q.2.1^2 + q.2.2^2)
noncomputable def egrad (f : Point → ℝ) (q : Point) : ℝ :=
  Real.sqrt ((deriv (xSlice f q) q.1)^2 + (deriv (wSlice f q) q.2.1)^2 +
    (deriv (ySlice f q) q.2.2)^2)
noncomputable def rescale (f : Point → ℝ) (q : Point) (r : ℝ) : Point → ℝ :=
  fun z => f (q.1 + r*z.1, q.2.1 + r*z.2.1, q.2.2 + r*z.2.2)

-- Unit-ball estimate, with finite upper bounds instead of totalized suprema.
-- The ball is Euclidean even though Point's ambient norm is a product norm.
noncomputable def P7Ball : Prop :=
  ∀ f : Point → ℝ, (∃ U : Set Point, IsOpen U ∧
    {z | enorm z ≤ 1} ⊆ U ∧ ContDiffOn ℝ 2 f U) →
    ∀ E L : ℝ, 0 ≤ E → 0 ≤ L →
      (∀ z : Point, enorm z ≤ 1 → |f z| ≤ E) →
      (∀ z : Point, enorm z ≤ 1 → |laplacian f z| ≤ L) →
        egrad f (0,0,0) ≤ 3*E + (5/2)*L

-- Separate PDE supplier. No gradient conclusion is hidden in this predicate.
noncomputable def P6Knot (d : KWTargetApproximation.Data) : Prop :=
  0 < d.a → KWMinimumTarget.ScalarData d → ∀ j : Fin 2, ∀ dp eta : ℝ,
    0 < dp → dp ≤ d.a/4 → 0 ≤ eta → eta + 2*dp/d.a ≤ 1/2 →
    FBound d j (2*dp) eta → ∀ q : Point, 0 < q.2.2 →
      Rp (KWTargetApproximation.center d j) q < 2*dp →
      q.2.2^2 * |laplacian (hKnot d j) q| ≤
        6*|hKnot d j q| + 7*Rp (KWTargetApproximation.center d j) q/(2*d.a)

theorem egrad_hKnot (d : KWTargetApproximation.Data) (j : Fin 2) (q : Point) :
    egrad (hKnot d j) q = gradE d j q := rfl

noncomputable def poly (q : Point) : ℝ := q.1^2 + q.2.2^2

theorem poly_c2 : ContDiff ℝ 2 poly := by
  exact (contDiff_fst.pow 2).add (contDiff_snd.snd.pow 2)

theorem poly_scaling :
    egrad (rescale poly (0,0,1) (1/4)) (0,0,0) =
      (1/4) * egrad poly (0,0,1) := by
  have hx : deriv (fun t : ℝ => t^2 + 1) 0 = 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).add_const 1).deriv using 1 <;> norm_num
  have hy : deriv (fun t : ℝ => (0 : ℝ)^2 + t^2) 1 = 2 := by
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).const_add ((0 : ℝ)^2)).deriv using 1 <;> norm_num
  have hx' : deriv (fun t : ℝ => ((1/4)*t)^2 + 1) 0 = 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).const_mul (1/4)).pow 2).add_const 1).deriv using 1 <;> norm_num
  have hy' : deriv (fun t : ℝ => (1 + (1/4)*t)^2) 0 = 1/2 := by
    convert ((((hasDerivAt_id (0 : ℝ)).const_mul (1/4)).const_add 1).pow 2).deriv using 1 <;> norm_num
  unfold egrad xSlice wSlice ySlice rescale poly
  simp only [zero_add, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), one_pow]
  simp only [hx, hx', hy', deriv_const, zero_pow (by decide : 2 ≠ 0), zero_add,
    show deriv (fun t : ℝ => t^2) 1 = 2 by simpa using hy]
  norm_num
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> norm_num
  rw [hs]
  norm_num
end KWNamed454
