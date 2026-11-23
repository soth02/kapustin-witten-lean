import IntegralVariance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Fixed-weight pair integrals and actual independent-radius derivatives.
The equality to a polynomial avoids differentiation under the integral sign.
No physical chain rule, varying-weight derivative, or PDE comparison is asserted. -/
noncomputable section
open MeasureTheory
namespace KWWeightedPairIntegral
variable {α : Type*} [MeasurableSpace α]

def F (μ : Measure α) (w t : α → ℝ) (r s y : ℝ) : ℝ :=
  (y/2) * ∫ i, w i * (r+t i*y) * (s+t i*y) ∂μ

def a (μ : Measure α) (w : α → ℝ) : ℝ := KWIntegralVariance.moment0 μ w / 2
def b (μ : Measure α) (w t : α → ℝ) : ℝ := KWIntegralVariance.moment1 μ w t / 2
def c (μ : Measure α) (w t : α → ℝ) : ℝ := KWIntegralVariance.moment2 μ w t / 2

variable (μ : Measure α) (w t : α → ℝ)
variable (h0 : Integrable w μ) (h1 : Integrable (fun i => w i*t i) μ)
  (h2 : Integrable (fun i => w i*(t i)^2) μ)

include h0 h1 h2

theorem F_eq_pairF (r s y : ℝ) :
    F μ w t r s y = KWMomentVariance.pairF r s y (a μ w) (b μ w t) (c μ w t) := by
  have heq : (fun i => w i*(r+t i*y)*(s+t i*y)) =
      (fun i => (r*s)*w i + ((r+s)*y)*(w i*t i) + y^2*(w i*(t i)^2)) := by
    funext i
    ring
  have hi : Integrable (fun i => (r*s)*w i + ((r+s)*y)*(w i*t i)) μ :=
    (h0.const_mul (r*s)).add (h1.const_mul ((r+s)*y))
  unfold F
  rw [heq, integral_add hi (h2.const_mul (y^2)),
    integral_add (h0.const_mul (r*s)) (h1.const_mul ((r+s)*y)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  unfold KWMomentVariance.pairF a b c KWIntegralVariance.moment0
    KWIntegralVariance.moment1 KWIntegralVariance.moment2
  ring

theorem hasDerivAt_r (r s y : ℝ) :
    HasDerivAt (fun z => F μ w t z s y)
      (KWMomentVariance.pairFr s y (a μ w) (b μ w t)) r := by
  simp_rw [F_eq_pairF μ w t h0 h1 h2]
  have hd := (((((hasDerivAt_id r).mul_const s).mul_const (a μ w)).add
    ((((hasDerivAt_id r).add_const s).mul_const y).mul_const (b μ w t))).add_const
      (y^2*c μ w t)).const_mul y
  convert hd using 1
  dsimp only [KWMomentVariance.pairFr, id_eq]
  ring

theorem hasDerivAt_s (r s y : ℝ) :
    HasDerivAt (fun z => F μ w t r z y)
      (KWMomentVariance.pairFs r y (a μ w) (b μ w t)) s := by
  simp_rw [F_eq_pairF μ w t h0 h1 h2]
  have hd := (((((hasDerivAt_id s).const_mul r).mul_const (a μ w)).add
    ((((hasDerivAt_id s).const_add r).mul_const y).mul_const (b μ w t))).add_const
      (y^2*c μ w t)).const_mul y
  convert hd using 1
  dsimp only [KWMomentVariance.pairFs, id_eq]
  ring

theorem deriv_r (r s y : ℝ) :
    deriv (fun z => F μ w t z s y) r =
      KWMomentVariance.pairFr s y (a μ w) (b μ w t) :=
  (hasDerivAt_r μ w t h0 h1 h2 r s y).deriv

theorem deriv_s (r s y : ℝ) :
    deriv (fun z => F μ w t r z y) s =
      KWMomentVariance.pairFs r y (a μ w) (b μ w t) :=
  (hasDerivAt_s μ w t h0 h1 h2 r s y).deriv

theorem hasDerivAt_rs (r s y : ℝ) :
    HasDerivAt (fun z => deriv (fun u => F μ w t u z y) r)
      (KWMomentVariance.pairFrs y (a μ w)) s := by
  simp_rw [deriv_r μ w t h0 h1 h2]
  simpa only [KWMomentVariance.pairFr, KWMomentVariance.pairFrs, mul_one, one_mul, id_eq] using
    (((hasDerivAt_id s).mul_const (a μ w)).add_const (y*b μ w t)).const_mul y

theorem deriv_rs (r s y : ℝ) :
    deriv (fun z => deriv (fun u => F μ w t u z y) r) s =
      KWMomentVariance.pairFrs y (a μ w) :=
  (hasDerivAt_rs μ w t h0 h1 h2 r s y).deriv

theorem determinant_identity (r s y : ℝ) :
    F μ w t r s y * deriv (fun z => deriv (fun u => F μ w t u z y) r) s -
      deriv (fun z => F μ w t z s y) r * deriv (fun z => F μ w t r z y) s =
      y^4 * (a μ w * c μ w t - (b μ w t)^2) := by
  rw [F_eq_pairF μ w t h0 h1 h2, deriv_rs μ w t h0 h1 h2,
    deriv_r μ w t h0 h1 h2, deriv_s μ w t h0 h1 h2]
  exact KWMomentVariance.pair_determinant_identity _ _ _ _ _ _

theorem determinant_nonnegative (hw : ∀ᵐ i ∂μ, 0 ≤ w i) (r s y : ℝ) :
    0 ≤ F μ w t r s y * deriv (fun z => deriv (fun u => F μ w t u z y) r) s -
      deriv (fun z => F μ w t z s y) r * deriv (fun z => F μ w t r z y) s := by
  rw [determinant_identity μ w t h0 h1 h2]
  apply mul_nonneg (by positivity)
  have hm := KWIntegralVariance.integral_moment_variance μ w t hw h0 h1 h2
  unfold a b c
  nlinarith

#print axioms F_eq_pairF
#print axioms hasDerivAt_r
#print axioms hasDerivAt_s
#print axioms hasDerivAt_rs
#print axioms determinant_identity
#print axioms determinant_nonnegative
end KWWeightedPairIntegral
