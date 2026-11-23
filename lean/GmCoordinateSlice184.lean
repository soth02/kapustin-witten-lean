import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
set_option autoImplicit false
namespace GmCoordinateSlice184
theorem radius_hasDeriv (x b : ℝ) (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b) :
    HasDerivAt (fun t : ℝ => Real.sqrt ((x + t) ^ 2 + b))
      (x / Real.sqrt (x ^ 2 + b)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa [add_comm] using (hasDerivAt_id (0 : ℝ)).add_const x
  have hp : HasDerivAt (fun t : ℝ => (x+t)^2+b) (2*x) 0 := by
    simpa using HasDerivAt.add_const b (hl.pow 2)
  have hs := hp.sqrt (by simpa using ne_of_gt hr)
  convert hs using 1 <;> simp <;> ring

theorem slice_contDiff (n : ℕ) (x b u v : ℝ)
    (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ n f (Real.sqrt (x ^ 2 + b))) :
    ContDiffAt ℝ n
      (fun t : ℝ => f (Real.sqrt ((x + t) ^ 2 + b)) *
        ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b))) 0 := by
  have hp : ContDiffAt ℝ n (fun t : ℝ => (x + t)^2 + b) 0 :=
    ((contDiffAt_const.add contDiffAt_id).pow 2).add contDiffAt_const
  have hs := hp.sqrt (by simpa using ne_of_gt hr)
  have hn : ContDiffAt ℝ n (fun t : ℝ => u + v*t) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hz : Real.sqrt ((x + (0 : ℝ))^2 + b) ≠ 0 := by
    simpa using ne_of_gt (Real.sqrt_pos.2 hr)
  have hff : ContDiffAt ℝ n f (Real.sqrt ((x + (0 : ℝ))^2 + b)) := by simpa using hf
  exact (hff.comp 0 hs).mul (hn.div hs hz)

theorem slice_hasDeriv (x b u v : ℝ)
    (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b) (f : ℝ → ℝ) (fp : ℝ)
    (hf : HasDerivAt f fp (Real.sqrt (x ^ 2 + b))) :
    HasDerivAt
      (fun t : ℝ => f (Real.sqrt ((x + t) ^ 2 + b)) *
        ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b)))
      (fp * (x / Real.sqrt (x ^ 2 + b)) * (u / Real.sqrt (x ^ 2 + b)) +
        f (Real.sqrt (x ^ 2 + b)) *
          (v / Real.sqrt (x ^ 2 + b) - u * x / (Real.sqrt (x ^ 2 + b)) ^ 3)) 0 := by
  have hs := radius_hasDeriv x b hb hr
  have hz : Real.sqrt (x^2+b) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hr)
  have hn : HasDerivAt (fun t : ℝ => u + v*t) v 0 := by
    have ht : HasDerivAt (fun t : ℝ => v*t) v 0 := by
      simpa using HasDerivAt.const_mul v (hasDerivAt_id (0 : ℝ))
    exact HasDerivAt.const_add u ht
  have hq := hn.div hs (by simpa using hz)
  have hc : HasDerivAt (fun t : ℝ => f (Real.sqrt ((x+t)^2+b)))
      (fp * (x / Real.sqrt (x^2+b))) 0 := by
    have hff : HasDerivAt f fp (Real.sqrt ((x + (0 : ℝ))^2+b)) := by simpa using hf
    exact hff.comp 0 hs
  have alg (r : ℝ) (h : r ≠ 0) :
      (v*r-u*(x/r))/r^2 = v/r-u*x/r^3 := by field_simp [h] <;> ring
  simpa only [add_zero, mul_zero, zero_add, alg _ hz] using hc.mul hq

theorem slice_deriv_bound (x b u v : ℝ)
    (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b)
    (hu : |u| ≤ Real.sqrt (x ^ 2 + b)) (hv : |v| ≤ 1)
    (f : ℝ → ℝ) (fp : ℝ)
    (hf : HasDerivAt f fp (Real.sqrt (x ^ 2 + b))) :
    |deriv
      (fun t : ℝ => f (Real.sqrt ((x + t) ^ 2 + b)) *
        ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b))) 0| ≤
      |fp| + 2 * |f (Real.sqrt (x ^ 2 + b))| / Real.sqrt (x ^ 2 + b) := by
  let r := Real.sqrt (x^2+b)
  have hrp : 0 < r := Real.sqrt_pos.2 hr
  have hr0 : r ≠ 0 := ne_of_gt hrp
  have hrs : r^2 = x^2+b := Real.sq_sqrt (le_of_lt hr)
  have hx : |x| ≤ r := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+r), sq_nonneg (x-r)]
  have hxq : |x / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
    simpa using hx
  have huq : |u / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
    simpa using hu
  have hvq : |v / r| ≤ 1/r := by
    rw [abs_div, abs_of_pos hrp]
    exact div_le_div_of_nonneg_right hv (le_of_lt hrp)
  have hux : |u*x/r^3| ≤ 1/r := by
    have alg (a c q : ℝ) (hq : q ≠ 0) : a*c/q^3 = (a/q)*(c/q)/q := by
      field_simp [hq] <;> ring <;> simp
    have he : u*x/r^3 = (u/r)*(x/r)/r := alg u x r hr0
    rw [he, abs_div, abs_mul, abs_of_pos hrp]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrp)
    nlinarith [abs_nonneg (u/r), abs_nonneg (x/r)]
  have hfirst : |fp*(x/r)*(u/r)| ≤ |fp| := by
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg fp, abs_nonneg (x/r), abs_nonneg (u/r),
      mul_le_mul_of_nonneg_left hxq (abs_nonneg fp)]
  have hsecond : |f r * (v/r-u*x/r^3)| ≤ |f r| * (2/r) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg (f r))
    calc
      |v/r-u*x/r^3| ≤ |v/r| + |u*x/r^3| := abs_sub _ _
      _ ≤ 1/r + 1/r := add_le_add hvq hux
      _ = 2/r := by ring
  rw [(slice_hasDeriv x b u v hb hr f fp hf).deriv]
  change |fp*(x/r)*(u/r)+f r*(v/r-u*x/r^3)| ≤ |fp|+2*|f r|/r
  calc
    _ ≤ |fp*(x/r)*(u/r)| + |f r*(v/r-u*x/r^3)| := abs_add _ _
    _ ≤ |fp| + |f r| *(2/r) := add_le_add hfirst hsecond
    _ = _ := by ring

end GmCoordinateSlice184
