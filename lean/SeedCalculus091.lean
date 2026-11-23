/-
  Packet 091 lane A — seed calculus for the literal family-I ground state.

  Explicit derivatives of the seed `f = (2h, h^2, h*s)`, the true derivative of
  `s = sqrt (1 - h^2)`, seed positivity, negativity of the three off-diagonal
  matrix entries, and the three seed equations

      (p * g i * (f i)')' = sum_j M i j * f j       (0 < h < 1)

  proved as `HasDerivAt` statements with the literal matrix right-hand sides.
  `sq h` is kept opaque throughout: every step uses `sq h ^ 2 = 1 - h ^ 2`
  rather than unfolding `Real.sqrt`.
-/
import SeedData091
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false

namespace KWFamilyI091

open Set

/-! ### Basic facts about `s = sqrt (1 - h^2)` -/

theorem one_sub_sq_pos {h : ℝ} (ha : -1 < h) (hb : h < 1) : (0:ℝ) < 1 - h ^ 2 := by
  nlinarith [mul_pos (show (0:ℝ) < 1 - h by linarith) (show (0:ℝ) < 1 + h by linarith)]

theorem sq_pos' {h : ℝ} (ha : -1 < h) (hb : h < 1) : 0 < sq h := by
  unfold sq
  exact Real.sqrt_pos.mpr (one_sub_sq_pos ha hb)

theorem sq_sq' {h : ℝ} (ha : -1 < h) (hb : h < 1) : (sq h) ^ 2 = 1 - h ^ 2 := by
  unfold sq
  exact Real.sq_sqrt (le_of_lt (one_sub_sq_pos ha hb))

theorem sq_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < sq h := sq_pos' (by linarith) h1

theorem sq_sq {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (sq h) ^ 2 = 1 - h ^ 2 :=
  sq_sq' (by linarith) h1

theorem sq_mul_sq {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : sq h * sq h = 1 - h ^ 2 := by
  rw [← pow_two]; exact sq_sq h0 h1

theorem hasDerivAt_sq {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : HasDerivAt sq (-h / sq h) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := one_sub_sq_pos (by linarith) h1
  have hne : (1 - h ^ 2) ≠ 0 := ne_of_gt hpos
  have hsne : sq h ≠ 0 := (sq_pos h0 h1).ne'
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * h)) h := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    exact HasDerivAt.const_sub (1:ℝ) h2
  have key0 := (Real.hasDerivAt_sqrt hne).comp h hinner
  have key : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (1 / (2 * Real.sqrt (1 - h ^ 2)) * -(2 * h)) h := key0
  have hv : -h / sq h = 1 / (2 * Real.sqrt (1 - h ^ 2)) * -(2 * h) := by
    have : sq h = Real.sqrt (1 - h ^ 2) := rfl
    rw [this] at hsne ⊢
    field_simp <;> ring
  rw [hv]
  exact key

/-! ### Seed derivatives and positivity -/

theorem hasDerivAt_f0 (h : ℝ) : HasDerivAt f0 2 h := by
  have hd := (hasDerivAt_id h).const_mul (2:ℝ)
  have hv : (2:ℝ) = 2 * 1 := by ring
  rw [hv]
  exact hd

theorem hasDerivAt_f1 (h : ℝ) : HasDerivAt f1 (2 * h) h := by
  simpa using hasDerivAt_pow 2 h

theorem hasDerivAt_f2 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt f2 ((1 - 2 * h ^ 2) / sq h) h := by
  have hsne : sq h ≠ 0 := (sq_pos h0 h1).ne'
  have hss : sq h * sq h = 1 - h ^ 2 := sq_mul_sq h0 h1
  have hd := (hasDerivAt_id h).mul (hasDerivAt_sq h0 h1)
  have hv : (1 - 2 * h ^ 2) / sq h = 1 * sq h + h * (-h / sq h) := by
    have e1 : 1 * sq h + h * (-h / sq h) = (sq h * sq h - h * h) / sq h := by
      field_simp <;> ring
    rw [e1, hss]
    ring
  rw [hv]
  exact hd

theorem f0_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < f0 h := by
  unfold f0; linarith

theorem f1_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < f1 h := by
  unfold f1; exact pow_pos h0 2

theorem f2_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < f2 h := by
  unfold f2; exact mul_pos h0 (sq_pos h0 h1)

/-! ### Negativity of the off-diagonal matrix entries -/

theorem M01_neg {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : M01 h < 0 := by
  unfold M01; linarith

theorem M02_neg {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : M02 h < 0 := by
  have hs := sq_pos h0 h1
  have hh : (0:ℝ) < h ^ 2 := pow_pos h0 2
  have hprod : 0 < sq h * (1 + h ^ 2) :=
    mul_pos hs (by positivity)
  unfold M02
  apply div_neg_of_neg_of_pos _ hh
  nlinarith [hprod]

theorem M12_neg {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : M12 h < 0 := by
  have hprod : 0 < h * sq h := mul_pos h0 (sq_pos h0 h1)
  unfold M12
  nlinarith [hprod]

/-! ### The three seed equations, with the literal matrix right-hand sides -/

theorem seed_eq0 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t => pw t * 1 * 2) (M00 h * f0 h + M01 h * f1 h + M02 h * f2 h) h := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hss : sq h * sq h = 1 - h ^ 2 := sq_mul_sq h0 h1
  have heq : (fun t : ℝ => pw t * 1 * 2) = fun t : ℝ => 2 - 2 * t ^ 2 := by
    funext t; unfold pw; ring
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
    simpa using hasDerivAt_pow 2 h
  have hbase : HasDerivAt (fun t : ℝ => pw t * 1 * 2) (-(2 * (2 * h))) h := by
    rw [heq]; exact HasDerivAt.const_sub (2:ℝ) (HasDerivAt.const_mul (2:ℝ) h2)
  have hcross : M02 h * f2 h = -4 * (sq h * sq h) * (1 + h ^ 2) / h := by
    unfold M02 f2; field_simp <;> ring
  have hv : M00 h * f0 h + M01 h * f1 h + M02 h * f2 h = -(2 * (2 * h)) := by
    rw [hcross, hss]
    unfold M00 M01 f0 f1
    field_simp <;> ring
  rw [hv]
  exact hbase

theorem seed_eq1 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t => pw t * 2 * (2 * t)) (M01 h * f0 h + M11 h * f1 h + M12 h * f2 h) h := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hss : sq h * sq h = 1 - h ^ 2 := sq_mul_sq h0 h1
  have heq : (fun t : ℝ => pw t * 2 * (2 * t)) = fun t : ℝ => 4 * t - 4 * t ^ 3 := by
    funext t; unfold pw; ring
  have h1' : HasDerivAt (fun t : ℝ => t) 1 h := hasDerivAt_id h
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * h ^ 2) h := by
    simpa using hasDerivAt_pow 3 h
  have hbase : HasDerivAt (fun t : ℝ => pw t * 2 * (2 * t)) (4 * 1 - 4 * (3 * h ^ 2)) h := by
    rw [heq]; exact HasDerivAt.sub (HasDerivAt.const_mul (4:ℝ) h1') (HasDerivAt.const_mul (4:ℝ) h3)
  have hcross : M12 h * f1 h = -8 * h ^ 3 * sq h := by
    unfold M12 f1; ring
  have hcross2 : M12 h * f2 h = -8 * h ^ 2 * (sq h * sq h) := by
    unfold M12 f2; ring
  have hv : M01 h * f0 h + M11 h * f1 h + M12 h * f2 h = 4 * 1 - 4 * (3 * h ^ 2) := by
    rw [hcross2, hss]
    unfold M01 M11 f0 f1
    field_simp <;> ring
  rw [hv]
  exact hbase

theorem seed_eq2 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t => pw t * 2 * ((1 - 2 * t ^ 2) / sq t))
      (M02 h * f0 h + M12 h * f1 h + M22 h * f2 h) h := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq h ≠ 0 := (sq_pos h0 h1).ne'
  have hss : sq h * sq h = 1 - h ^ 2 := sq_mul_sq h0 h1
  have hpne : (1:ℝ) - h ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos (by linarith) h1)
  -- on `Ioo (-1) 1` the function is `2 * s * (1 - 2 t^2)`
  have hmem : Ioo (-1 : ℝ) 1 ∈ nhds h := Ioo_mem_nhds (by linarith) h1
  have hpt : ∀ t ∈ Ioo (-1 : ℝ) 1,
      pw t * 2 * ((1 - 2 * t ^ 2) / sq t) = 2 * sq t * (1 - 2 * t ^ 2) := by
    intro t ht
    have hst : sq t ≠ 0 := (sq_pos' ht.1 ht.2).ne'
    have hst2 : sq t * sq t = 1 - t ^ 2 := by rw [← pow_two]; exact sq_sq' ht.1 ht.2
    unfold pw
    rw [← hst2]
    field_simp
    ring
  have hda : HasDerivAt (fun t : ℝ => 2 * sq t) (2 * (-h / sq h)) h :=
    (hasDerivAt_sq h0 h1).const_mul (2:ℝ)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
    simpa using hasDerivAt_pow 2 h
  have hdb : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2) (-(2 * (2 * h))) h :=
    HasDerivAt.const_sub (1:ℝ) (HasDerivAt.const_mul (2:ℝ) h2)
  have hd : HasDerivAt (fun t : ℝ => 2 * sq t * (1 - 2 * t ^ 2))
      (2 * (-h / sq h) * (1 - 2 * h ^ 2) + 2 * sq h * -(2 * (2 * h))) h := hda.mul hdb
  have hbase : HasDerivAt (fun t : ℝ => pw t * 2 * ((1 - 2 * t ^ 2) / sq t))
      (2 * (-h / sq h) * (1 - 2 * h ^ 2) + 2 * sq h * -(2 * (2 * h))) h :=
    hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem hpt)
  have eA : M02 h * f0 h + M12 h * f1 h + M22 h * f2 h
      = (sq h * sq h) * (-2 * h * (5 - 6 * h ^ 2) / (1 - h ^ 2)) / sq h := by
    unfold M02 M12 M22 f0 f1 f2
    field_simp <;> ring
  have eB : 2 * (-h / sq h) * (1 - 2 * h ^ 2) + 2 * sq h * -(2 * (2 * h))
      = (2 * (-h) * (1 - 2 * h ^ 2) + (sq h * sq h) * (-8 * h)) / sq h := by
    field_simp <;> ring
  have hv : M02 h * f0 h + M12 h * f1 h + M22 h * f2 h
      = 2 * (-h / sq h) * (1 - 2 * h ^ 2) + 2 * sq h * -(2 * (2 * h)) := by
    rw [eA, eB, hss]
    field_simp <;> ring
  rw [hv]
  exact hbase

#print axioms sq_pos
#print axioms sq_sq
#print axioms hasDerivAt_sq
#print axioms hasDerivAt_f0
#print axioms hasDerivAt_f1
#print axioms hasDerivAt_f2
#print axioms f0_pos
#print axioms f1_pos
#print axioms f2_pos
#print axioms M01_neg
#print axioms M02_neg
#print axioms M12_neg
#print axioms seed_eq0
#print axioms seed_eq1
#print axioms seed_eq2

end KWFamilyI091
