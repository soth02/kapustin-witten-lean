import Bounds
import GmCoordinateMonomialDerivative187
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
set_option autoImplicit false
namespace GmCoordinateSixJetBound190
theorem coordinate_sixjet_bound190
    (q0 s0 m : ℕ) (hQ : q0 + s0 ≤ 2) (hm : m ≤ 6)
    (x b u v w z r : ℝ)
    (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b)
    (hrdef : r = Real.sqrt (x ^ 2 + b))
    (hu : |u| ≤ r) (hw : |w| ≤ r)
    (hv : |v| ≤ 1) (hz : |z| ≤ 1)
    (f : ℝ → ℝ) (hf : ContDiffAt ℝ 6 f r) :
    |iteratedDeriv m
      (fun t : ℝ =>
        f (Real.sqrt ((x + t) ^ 2 + b)) *
          ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ q0 *
          ((w + z * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ s0) 0| ≤
      (∏ j ∈ Finset.range m, (3 * (j : ℝ) + 5)) *
        (∑ k ∈ Finset.range (m + 1),
          |iteratedDeriv k f r| / r ^ (m - k)) := by
  obtain ⟨N,c,e,hi,hc,he⟩ :=
    GmFiniteCoordinateCertificate190.finite_coordinate_certificate190 q0 s0 m hQ hm
  obtain ⟨hrp,hxr⟩ := radius_bounds x b r hb hr hrdef
  have norm_div (a : ℝ) (ha : |a| ≤ r) : |a/r| ≤ 1 := by
    rw [abs_div, abs_of_pos hrp]
    exact (div_le_one hrp).2 ha
  let J : ℝ := ∑ k ∈ Finset.range (m+1), |iteratedDeriv k f r| / r^(m-k)
  have hj0 (k : ℕ) : 0 ≤ |iteratedDeriv k f r| / r^(m-k) :=
    div_nonneg (abs_nonneg _) (le_of_lt (pow_pos hrp _))
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun k _ => hj0 k)
  have hjet (i : Fin N) : |iteratedDeriv (e i 0) f r| / r^(m-e i 0) ≤ J := by
    exact Finset.single_le_sum (fun k _ => hj0 k)
      (Finset.mem_range.2 (by have := (hi i).1; omega))
  rw [he x b u v w z r hb hr hrdef f hf]
  calc
    _ ≤ ∑ i : Fin N, |(c i : ℝ) * v^(e i 4) * z^(e i 5) *
        iteratedDeriv (e i 0) f r * (x/r)^(e i 1) * (u/r)^(e i 2) *
        (w/r)^(e i 3) / r^(m-e i 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, |(c i : ℝ)| * J := by
      apply Finset.sum_le_sum
      intro i _
      exact (term_bound (c i : ℝ) v z (iteratedDeriv (e i 0) f r)
        (x/r) (u/r) (w/r) r m (e i 0) (e i 1) (e i 2) (e i 3)
        (e i 4) (e i 5) hrp hv hz (norm_div x hxr) (norm_div u hu)
        (norm_div w hw)).trans (mul_le_mul_of_nonneg_left (hjet i) (abs_nonneg _))
    _ = (∑ i : Fin N, |(c i : ℝ)|) * J := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hJ
end GmCoordinateSixJetBound190
