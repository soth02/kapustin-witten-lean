import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace Input2L4Congruence1638
theorem entry00 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (1) * (1) * (-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16) = ((12 * (b ^ 2) ^ 2 * k - 5 * (b ^ 2) ^ 2 - 4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k - 3 * (b ^ 2) - 8) /
          (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry01 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (1) * (r/s) * ( -s*r) = ( (b ^ 2) - 1) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry02 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (1) * (r*b) * ( -(2*b^2*k-b^2-2)/(2*b*r)) = ( -(2 * (b ^ 2) * k - (b ^ 2) - 2) / 2) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry03 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (1) * (b/s) * ( -s*r^2/b) = ( (b ^ 2) - 1) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry10 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r/s) * (1) * (-s*r) = ((b ^ 2) - 1) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry11 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r/s) * (r/s) * ( -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16) = ( (1 - (b ^ 2)) / 2 * ((4 * (b ^ 2) ^ 2 * k - 9 * (b ^ 2) ^ 2 - 4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k + 13 * (b ^ 2) - 8) /
          (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry12 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r/s) * (r*b) * ( -s*(b^2+1)/b) = ( ((b ^ 2) - 1) * ((b ^ 2) + 1)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry13 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r/s) * (b/s) * ( -b*(2*k-1)/(2*r)) = ( -((b ^ 2) * (2 * k - 1)) / 4) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry20 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r*b) * (1) * (-(2*b^2*k-b^2-2)/(2*b*r)) = (-(2 * (b ^ 2) * k - (b ^ 2) - 2) / 2) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry21 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r*b) * (r/s) * ( -s*(b^2+1)/b) = ( ((b ^ 2) - 1) * ((b ^ 2) + 1)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry22 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r*b) * (r*b) * ( -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/16) = ( (b ^ 2) * (1 - (b ^ 2)) * ((4 * (b ^ 2) ^ 2 * k - 9 * (b ^ 2) ^ 2 -
          4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k + 21 * (b ^ 2) - 16) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry23 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (r*b) * (b/s) * ( -s*r*(b^2+2)/b^2) = (
        ((b ^ 2) - 1) * ((b ^ 2) + 2)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry30 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (b/s) * (1) * (-s*r^2/b) = ((b ^ 2) - 1) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry31 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (b/s) * (r/s) * ( -b*(2*k-1)/(2*r)) = ( -((b ^ 2) * (2 * k - 1)) / 4) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry32 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (b/s) * (r*b) * ( -s*r*(b^2+2)/b^2) = ( ((b ^ 2) - 1) * ((b ^ 2) + 2)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

theorem entry33 (b k r s : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : b^2-1 ≠ 0) (hr2 : r^2 = 1-b^2) (hs2 : s^2 = 2) :
    (b/s) * (b/s) * ( (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/16) = ( (b ^ 2) / 2 * (-(4 * (b ^ 2) ^ 2 * k + 5 * (b ^ 2) ^ 2 +
          4 * (b ^ 2) * k ^ 2 - 4 * (b ^ 2) * k - 13 * (b ^ 2) + 8) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16)) := by
  have hr4 : r^4 = (1-b^2)^2 := by calc
    r^4 = (r^2)^2 := by ring
    _ = (1-b^2)^2 := by rw [hr2]
  field_simp [hb, hr, hs, hx]
  <;> ring_nf <;> (try simp only [hr2, hs2, hr4]) <;> ring

set_option maxHeartbeats 800000 in
theorem literal_congruence (b k : ℝ) (hb0 : 0 < b) (hb1 : b < 1)
    (P R : Fin 4 → Fin 4 → ℝ) (e : Fin 4 → ℝ)
    (hP : P = let r := Real.sqrt (1-b^2); let s := Real.sqrt 2; ![![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b],
 ![-s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*(b^2+1)/b, -b*(2*k-1)/(2*r)],
 ![-(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*r*(b^2+2)/b^2],
 ![-s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/16]])
    (he : e = ![1, Real.sqrt (1-b^2) / Real.sqrt 2, Real.sqrt (1-b^2)*b, b / Real.sqrt 2])
    (hR : R = ![![(12 * (b ^ 2) ^ 2 * k - 5 * (b ^ 2) ^ 2 - 4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k - 3 * (b ^ 2) - 8) /
          (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16, (b ^ 2) - 1, -(2 * (b ^ 2) * k - (b ^ 2) - 2) / 2, (b ^ 2) - 1],
      ![(b ^ 2) - 1, (1 - (b ^ 2)) / 2 * ((4 * (b ^ 2) ^ 2 * k - 9 * (b ^ 2) ^ 2 - 4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k + 13 * (b ^ 2) - 8) /
          (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16), ((b ^ 2) - 1) * ((b ^ 2) + 1), -((b ^ 2) * (2 * k - 1)) / 4],
      ![-(2 * (b ^ 2) * k - (b ^ 2) - 2) / 2, ((b ^ 2) - 1) * ((b ^ 2) + 1), (b ^ 2) * (1 - (b ^ 2)) * ((4 * (b ^ 2) ^ 2 * k - 9 * (b ^ 2) ^ 2 -
          4 * (b ^ 2) * k ^ 2 + 4 * (b ^ 2) * k + 21 * (b ^ 2) - 16) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16),
        ((b ^ 2) - 1) * ((b ^ 2) + 2)],
      ![(b ^ 2) - 1, -((b ^ 2) * (2 * k - 1)) / 4, ((b ^ 2) - 1) * ((b ^ 2) + 2), (b ^ 2) / 2 * (-(4 * (b ^ 2) ^ 2 * k + 5 * (b ^ 2) ^ 2 +
          4 * (b ^ 2) * k ^ 2 - 4 * (b ^ 2) * k - 13 * (b ^ 2) + 8) / (4 * (b ^ 2) * ((b ^ 2) - 1)) + 1 / (4 * (b ^ 2)) + 3 / 16)]]) :
    ∀ i j, e i * e j * P i j = R i j := by
  have hb : b ≠ 0 := ne_of_gt hb0
  have hb2 : b^2 < 1 := by nlinarith
  have hrp : 0 < 1-b^2 := by linarith
  have hr2 : (Real.sqrt (1-b^2))^2 = 1-b^2 := Real.sq_sqrt (le_of_lt hrp)
  have hs2 : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt (1-b^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrp)
  have hs : Real.sqrt (2:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hx : b^2-1 ≠ 0 := by intro h; linarith
  subst P R e
  intro i j
  fin_cases i <;> fin_cases j
  · exact entry00 b k _ _ hb hr hs hx hr2 hs2
  · exact entry01 b k _ _ hb hr hs hx hr2 hs2
  · exact entry02 b k _ _ hb hr hs hx hr2 hs2
  · exact entry03 b k _ _ hb hr hs hx hr2 hs2
  · exact entry10 b k _ _ hb hr hs hx hr2 hs2
  · exact entry11 b k _ _ hb hr hs hx hr2 hs2
  · exact entry12 b k _ _ hb hr hs hx hr2 hs2
  · exact entry13 b k _ _ hb hr hs hx hr2 hs2
  · exact entry20 b k _ _ hb hr hs hx hr2 hs2
  · exact entry21 b k _ _ hb hr hs hx hr2 hs2
  · exact entry22 b k _ _ hb hr hs hx hr2 hs2
  · exact entry23 b k _ _ hb hr hs hx hr2 hs2
  · exact entry30 b k _ _ hb hr hs hx hr2 hs2
  · exact entry31 b k _ _ hb hr hs hx hr2 hs2
  · exact entry32 b k _ _ hb hr hs hx hr2 hs2
  · exact entry33 b k _ _ hb hr hs hx hr2 hs2
end Input2L4Congruence1638
