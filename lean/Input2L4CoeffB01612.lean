import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false
open scoped Matrix BigOperators
namespace Input2L4CoeffB01612

theorem entry00
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 0 0 = (Wᵀ * W + P + Qp) 0 0 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry01
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 0 1 = (Wᵀ * W + P + Qp) 0 1 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry02
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 0 2 = (Wᵀ * W + P + Qp) 0 2 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry03
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 0 3 = (Wᵀ * W + P + Qp) 0 3 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry10
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 1 0 = (Wᵀ * W + P + Qp) 1 0 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry11
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 1 1 = (Wᵀ * W + P + Qp) 1 1 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry12
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 1 2 = (Wᵀ * W + P + Qp) 1 2 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem entry13
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    : (Vᵀ * V) 1 3 = (Wᵀ * W + P + Qp) 1 3 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrn : r ≠ 0 := ne_of_gt hr0
  have hr3 : r ^ 3 = r * (1 - b ^ 2) := by
    calc r ^ 3 = r * r ^ 2 := by ring
         _ = r * (1 - b ^ 2) := by rw [hr]
  have hr5 : r ^ 5 = r * (1 - b ^ 2) ^ 2 := by
    calc r ^ 5 = r * (r ^ 2) ^ 2 := by ring
         _ = r * (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr4 : r ^ 4 = (1 - b ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
         _ = (1 - b ^ 2) ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = (1 - b ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
         _ = (1 - b ^ 2) ^ 3 := by rw [hr]
  have hr8 : r ^ 8 = (1 - b ^ 2) ^ 4 := by
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
         _ = (1 - b ^ 2) ^ 4 := by rw [hr]
  subst V; subst W; subst P; subst Qp
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  field_simp [hb0, hrn] <;> ring_nf <;>
    (try simp only [hr8, hr6, hr5, hr4, hr3, hr, hs]) <;> ring

theorem l4_coeff_b01
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    (i j : Fin 4) (hi : i = 0 ∨ i = 1) :
    (Vᵀ * V) i j = (Wᵀ * W + P + Qp) i j := by
  rcases hi with rfl | rfl <;> fin_cases j
  · exact entry00 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry01 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry02 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry03 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry10 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry11 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry12 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp
  · exact entry13 k b r s hb hr0 hr hs V W P Qp hV hW hP hQp

end Input2L4CoeffB01612
