import GmCoordinateSlice184
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
set_option autoImplicit false
namespace GmCoordinateMonomialDerivative187

-- The coefficient kills the truncated predecessor at exponent zero.
private theorem coeff_pow (n : Nat) (c : Real) :
    (n : Nat) * c ^ (n - 1) * c = (n : Nat) * c ^ n := by
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

private theorem affine_power (n : Nat) (c d x r : Real) (hr : r ≠ 0)
    (R : Real → Real) (hR : HasDerivAt R (x/r) 0) (hval : R 0 = r) :
    HasDerivAt (fun t : Real => ((c+d*t)/R t)^n)
      ((n:Real)*(c/r)^(n-1)*d/r - (n:Real)*(c/r)^n*x/r^2) 0 := by
  have hn : HasDerivAt (fun t : Real => c+d*t) d 0 := by
    simpa using ((hasDerivAt_id (0:Real)).const_mul d).const_add c
  have hh := (hn.div hR (by rw [hval]; exact hr)).pow n
  simp only [mul_zero, add_zero, hval] at hh
  apply hh.congr_deriv
  have hc := coeff_pow n (c/r)
  calc
    _ = (n:Real)*(c/r)^(n-1)*d/r -
        ((n:Real)*(c/r)^(n-1)*(c/r))*x/r^2 := by field_simp [hr]; ring
    _ = _ := by rw [hc]

theorem monomial_hasDeriv
    (a p q s : ℕ) (x b u v w z r : ℝ)
    (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b)
    (hrdef : r = Real.sqrt (x ^ 2 + b))
    (f : ℝ → ℝ) (fp : ℝ) (hf : HasDerivAt f fp r) :
    HasDerivAt
      (fun t : ℝ =>
        f (Real.sqrt ((x + t) ^ 2 + b)) *
          ((x + t) / Real.sqrt ((x + t) ^ 2 + b)) ^ p *
          ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ q *
          ((w + z * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ s /
          Real.sqrt ((x + t) ^ 2 + b) ^ a)
      (fp * (x / r) ^ (p + 1) * (u / r) ^ q * (w / r) ^ s / r ^ a +
        f r / r ^ (a + 1) *
          ((p : ℝ) * (x / r) ^ (p - 1) * (u / r) ^ q * (w / r) ^ s +
            (q : ℝ) * v * (x / r) ^ p * (u / r) ^ (q - 1) * (w / r) ^ s +
            (s : ℝ) * z * (x / r) ^ p * (u / r) ^ q * (w / r) ^ (s - 1) -
            ((a + p + q + s : ℕ) : ℝ) *
              (x / r) ^ (p + 1) * (u / r) ^ q * (w / r) ^ s)) 0 := by
  have hrp : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.2 hr
  have hr0 : r ≠ 0 := ne_of_gt hrp
  have hrs : r^2 = x^2+b := by rw [hrdef]; exact Real.sq_sqrt (le_of_lt hr)
  let R : Real → Real := fun t => Real.sqrt ((x+t)^2+b)
  have hval : R 0 = r := by simp [R, hrdef]
  have hR : HasDerivAt R (x/r) 0 := by
    simpa only [hrdef] using GmCoordinateSlice184.radius_hasDeriv x b hb hr
  have hff : HasDerivAt f fp (R 0) := by rw [hval]; exact hf
  have hF := hff.comp 0 hR
  have hP := affine_power p x 1 x r hr0 R hR hval
  have hQ := affine_power q u v x r hr0 R hR hval
  have hS := affine_power s w z x r hr0 R hR hval
  have hA := hR.pow a
  rw [hval] at hA
  have hA' : HasDerivAt (fun t => R t ^ a)
      ((a:Real)*r^a*x/r^2) 0 := by
    apply hA.congr_deriv
    have hc := coeff_pow a r
    calc
      _ = ((a:Real)*r^(a-1)*r)*x/r^2 := by field_simp [hr0]; ring
      _ = _ := by rw [hc]
  have hh := (((hF.mul hP).mul hQ).mul hS).div hA'
    (by rw [hval]; exact pow_ne_zero a hr0)
  simp only [Function.comp_apply, hval, mul_zero, add_zero, one_mul, mul_one] at hh
  change HasDerivAt
    (fun t => f (R t) * ((x+t)/R t)^p * ((u+v*t)/R t)^q *
      ((w+z*t)/R t)^s / R t^a) _ 0
  apply hh.congr_deriv
  simp only [pow_succ, Nat.cast_add]
  field_simp [hr0]
  <;> ring

end GmCoordinateMonomialDerivative187
