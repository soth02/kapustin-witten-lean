import Input1StepACutoff
import Input1AreaPositive059
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717
open scoped InnerProductSpace RealInnerProductSpace Topology
namespace Input1Case1Current

def mass (u v : ℂ) : ℝ := Complex.normSq u + Complex.normSq v

/-- In the repository's Cartesian order (x,y,t), the normal component is last. -/
def current (u v : ℂ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![2*(u.re*v.im-u.im*v.re),
    2*(u.re*v.re+u.im*v.im), Complex.normSq v - Complex.normSq u]

theorem mass_nonneg (u v : ℂ) : 0 ≤ mass u v :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem norm_current (u v : ℂ) : ‖current u v‖ = mass u v := by
  have h : ‖current u v‖ ^ 2 = (mass u v)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [current, mass, Fin.sum_univ_three, sq_abs, Real.norm_eq_abs, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (current u v), mass_nonneg u v]

def radial (p : Sphere) (u v : ℂ) : ℝ := ⟪current u v, p.val⟫_ℝ
def normal (p : Sphere) (u v : ℂ) : ℝ := (current u v) 2 - tau p * radial p u v

theorem abs_radial (p : Sphere) (u v : ℂ) : |radial p u v| ≤ mass u v := by
  have h := abs_real_inner_le_norm (current u v) p.val
  rwa [norm_current, mem_sphere_zero_iff_norm.mp p.property, mul_one] at h

theorem tau_abs_le (p : Sphere) : |tau p| ≤ 1 := by
  have hn := congrArg (fun r : ℝ => r^2) (mem_sphere_zero_iff_norm.mp p.property)
  change ‖p.val‖^2 = (1:ℝ)^2 at hn
  rw [PiLp.norm_sq_eq_of_L2] at hn
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow] at hn
  unfold tau
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)],
    by nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)]⟩

theorem abs_normal (p : Sphere) (u v : ℂ) : |normal p u v| ≤ 2 * mass u v := by
  have hc : |(current u v) 2| ≤ mass u v := by
    change |Complex.normSq v - Complex.normSq u| ≤ Complex.normSq u + Complex.normSq v
    exact abs_le.mpr ⟨by linarith [Complex.normSq_nonneg v], by linarith [Complex.normSq_nonneg u]⟩
  have ht := mul_le_mul (tau_abs_le p) (abs_radial p u v) (abs_nonneg _) zero_le_one
  rw [one_mul] at ht
  exact (abs_sub _ _).trans (by rw [abs_mul]; linarith)

def weight (t : ℝ) : ℝ := 3*(1+3*t^2) / (t*(3+t^2))

theorem weight_bounds {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    3 ≤ weight t ∧ weight t ≤ 12 / t ^ 2 := by
  have hden : 0 < t * (3+t^2) := by positivity
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg (1-t))]
  · unfold weight
    rw [div_le_div_iff₀ hden (sq_pos_of_pos ht)]
    have h2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ t+1)]
    have hh := mul_le_mul_of_nonneg_right (show 3*(1+3*t^2) ≤ 12 by linarith) (sq_nonneg t)
    nlinarith [mul_nonneg ht.le (sq_nonneg t), mul_nonneg ht.le (sub_nonneg.mpr ht1)]

def bulk (lambda : ℝ) (p : Sphere) (u v : ℂ) : ℝ :=
  weight (tau p) * mass u v - (1-lambda) * radial p u v

theorem bulk_lower (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (p : Sphere) (hp : p ∈ upper) (u v : ℂ) : (5/2 : ℝ) * mass u v ≤ bulk lambda p u v := by
  have ht := (le_abs_self (tau p)).trans (tau_abs_le p)
  have hw := mul_le_mul_of_nonneg_right (weight_bounds (show 0 < tau p from hp) ht).1 (mass_nonneg u v)
  have ha : |1-lambda| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr := mul_le_mul ha (abs_radial p u v) (abs_nonneg _) (by norm_num)
  have hs := (le_abs_self ((1-lambda)*radial p u v)).trans (by simpa only [abs_mul] using hr)
  unfold bulk
  linarith

end Input1Case1Current
#print axioms Input1Case1Current.norm_current
#print axioms Input1Case1Current.bulk_lower
