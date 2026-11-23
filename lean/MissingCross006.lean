/-
Branch finite-block-sparse-006 -- the 76 ordered cross-block pairs of the
STRUCTURAL table `KWJoin097.KtabAsm097` that the accepted review-097 lane C
modules do not carry.  Sparse-contraction route: each column has one or two
nonzero entries, so every contraction reduces to at most four table entries,
and each of the 140 entries needed here is individually zero once the positive
denominators are cleared with `s = sqrt (1 - h^2)`, `s^2 = 1 - h^2`.
Only four distinct scalar shapes (and their negations) occur.
-/
import SparseRestrictions097
import PhysicalK2Final097
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace KWFinite006
open Finset KWMatrix062 KWCoords096 KWSparse097 KWPhysK2096 KWJoin097 KWRestr097

/-! ### One denominator clearing per scalar shape. -/

theorem e1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e2n (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e1n (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e3 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e3n (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e4 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

theorem e4n (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 = 0 := by
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  field_simp
  first
    | linear_combination (1) * hs2
    | linear_combination -((1) * hs2)
    | linear_combination (2) * hs2
    | linear_combination -((2) * hs2)
    | linear_combination (h) * hs2
    | linear_combination -((h) * hs2)
    | linear_combination ((2:ℝ)*h) * hs2
    | linear_combination -(((2:ℝ)*h) * hs2)
    | linear_combination (sq096 h) * hs2
    | linear_combination -((sq096 h) * hs2)
    | linear_combination (h*sq096 h) * hs2
    | linear_combination -((h*sq096 h) * hs2)
    | linear_combination ((2:ℝ)*h*sq096 h) * hs2
    | linear_combination -(((2:ℝ)*h*sq096 h) * hs2)
    | linear_combination (h^2) * hs2
    | linear_combination -((h^2) * hs2)
    | linear_combination (sq096 h^2) * hs2
    | linear_combination -((sq096 h^2) * hs2)
    | linear_combination (h^2*sq096 h) * hs2
    | linear_combination -((h^2*sq096 h) * hs2)
    | linear_combination (h*sq096 h^2) * hs2
    | linear_combination -((h*sq096 h^2) * hs2)
    | linear_combination (h^3) * hs2
    | linear_combination -((h^3) * hs2)
    | linear_combination (sq096 h^3) * hs2
    | linear_combination -((sq096 h^3) * hs2)
    | linear_combination (h*sq096 h^3) * hs2
    | linear_combination -((h*sq096 h^3) * hs2)
    | linear_combination (h^3*sq096 h) * hs2
    | linear_combination -((h^3*sq096 h) * hs2)
    | linear_combination (h^2*sq096 h^2) * hs2
    | linear_combination -((h^2*sq096 h^2) * hs2)
    | linear_combination (h*sq096 h^4) * hs2 
    | linear_combination -((h*sq096 h^4) * hs2) 
    | linear_combination (sq096 h^4) * hs2 
    | linear_combination (h^2*sq096 h^4) * hs2 
    | linear_combination -((h^2*sq096 h^4) * hs2) 
    | nlinarith [hs2, sq_nonneg h, sq_nonneg (sq096 h)]

/-! ### The 140 needed table entries, each individually zero. -/

theorem ka_0_4 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (4 : Fin 48) = Rtab097 h (0 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem v_0_4 (h : ℝ) : Rtab097 h (0 : Fin 24) (4 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_0_4 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (0 : Fin 48) (4 : Fin 48) = 0 := by
  rw [ka_0_4, v_0_4]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_0_8 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (8 : Fin 48) = Rtab097 h (0 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem v_0_8 (h : ℝ) : Rtab097 h (0 : Fin 24) (8 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_0_8 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (0 : Fin 48) (8 : Fin 48) = 0 := by
  rw [ka_0_8, v_0_8]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_0_10 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (10 : Fin 48) = Rtab097 h (0 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem v_0_10 (h : ℝ) : Rtab097 h (0 : Fin 24) (10 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_0_10 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (0 : Fin 48) (10 : Fin 48) = 0 := by
  rw [ka_0_10, v_0_10]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_0_14 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (14 : Fin 48) = Rtab097 h (0 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem v_0_14 (h : ℝ) : Rtab097 h (0 : Fin 24) (14 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_0_14 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (0 : Fin 48) (14 : Fin 48) = 0 := by
  rw [ka_0_14, v_0_14]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_0_39 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (39 : Fin 48) = -2 * Stab097 h (0 : Fin 24) (15 : Fin 24) := rfl
theorem v_0_39 (h : ℝ) : Stab097 h (0 : Fin 24) (15 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_0_39 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (0 : Fin 48) (39 : Fin 48) = 0 := by
  rw [ka_0_39, v_0_39]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_21_5 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (5 : Fin 48) = Rtab097 h (21 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem v_21_5 (h : ℝ) : Rtab097 h (21 : Fin 24) (5 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_21_5 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (21 : Fin 48) (5 : Fin 48) = 0 := by
  rw [ka_21_5, v_21_5]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_21_7 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (7 : Fin 48) = Rtab097 h (21 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem v_21_7 (h : ℝ) : Rtab097 h (21 : Fin 24) (7 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_21_7 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (21 : Fin 48) (7 : Fin 48) = 0 := by
  rw [ka_21_7, v_21_7]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_21_11 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (11 : Fin 48) = Rtab097 h (21 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem v_21_11 (h : ℝ) : Rtab097 h (21 : Fin 24) (11 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_21_11 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (21 : Fin 48) (11 : Fin 48) = 0 := by
  rw [ka_21_11, v_21_11]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_21_13 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (13 : Fin 48) = Rtab097 h (21 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem v_21_13 (h : ℝ) : Rtab097 h (21 : Fin 24) (13 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_21_13 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (21 : Fin 48) (13 : Fin 48) = 0 := by
  rw [ka_21_13, v_21_13]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_21_42 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (42 : Fin 48) = -2 * Stab097 h (21 : Fin 24) (18 : Fin 24) := rfl
theorem v_21_42 (h : ℝ) : Stab097 h (21 : Fin 24) (18 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_21_42 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (21 : Fin 48) (42 : Fin 48) = 0 := by
  rw [ka_21_42, v_21_42]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_3_1 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (1 : Fin 48) = Rtab097 h (3 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_3_1 (h : ℝ) : Rtab097 h (3 : Fin 24) (1 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_3_1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (3 : Fin 48) (1 : Fin 48) = 0 := by
  rw [ka_3_1, v_3_1]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_3_23 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (23 : Fin 48) = Rtab097 h (3 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_3_23 (h : ℝ) : Rtab097 h (3 : Fin 24) (23 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_3_23 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (3 : Fin 48) (23 : Fin 48) = 0 := by
  rw [ka_3_23, v_3_23]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_9_1 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (1 : Fin 48) = Rtab097 h (9 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_9_1 (h : ℝ) : Rtab097 h (9 : Fin 24) (1 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_9_1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (9 : Fin 48) (1 : Fin 48) = 0 := by
  rw [ka_9_1, v_9_1]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_9_23 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (23 : Fin 48) = Rtab097 h (9 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_9_23 (h : ℝ) : Rtab097 h (9 : Fin 24) (23 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_9_23 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (9 : Fin 48) (23 : Fin 48) = 0 := by
  rw [ka_9_23, v_9_23]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_6_2 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (2 : Fin 48) = Rtab097 h (6 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_6_2 (h : ℝ) : Rtab097 h (6 : Fin 24) (2 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_6_2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (6 : Fin 48) (2 : Fin 48) = 0 := by
  rw [ka_6_2, v_6_2]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_6_22 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (22 : Fin 48) = Rtab097 h (6 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_6_22 (h : ℝ) : Rtab097 h (6 : Fin 24) (22 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_6_22 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (6 : Fin 48) (22 : Fin 48) = 0 := by
  rw [ka_6_22, v_6_22]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_12_2 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (2 : Fin 48) = Rtab097 h (12 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_12_2 (h : ℝ) : Rtab097 h (12 : Fin 24) (2 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_12_2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (12 : Fin 48) (2 : Fin 48) = 0 := by
  rw [ka_12_2, v_12_2]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_12_22 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (22 : Fin 48) = Rtab097 h (12 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_12_22 (h : ℝ) : Rtab097 h (12 : Fin 24) (22 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_12_22 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (12 : Fin 48) (22 : Fin 48) = 0 := by
  rw [ka_12_22, v_12_22]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_18_0 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (0 : Fin 48) = Rtab097 h (18 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_18_0 (h : ℝ) : Rtab097 h (18 : Fin 24) (0 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_18_0 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (18 : Fin 48) (0 : Fin 48) = 0 := by
  rw [ka_18_0, v_18_0]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_18_45 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (45 : Fin 48) = -2 * Stab097 h (18 : Fin 24) (21 : Fin 24) := rfl
theorem v_18_45 (h : ℝ) : Stab097 h (18 : Fin 24) (21 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_18_45 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (18 : Fin 48) (45 : Fin 48) = 0 := by
  rw [ka_18_45, v_18_45]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_15_21 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (21 : Fin 48) = Rtab097 h (15 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_15_21 (h : ℝ) : Rtab097 h (15 : Fin 24) (21 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_15_21 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (15 : Fin 48) (21 : Fin 48) = 0 := by
  rw [ka_15_21, v_15_21]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_15_24 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (24 : Fin 48) = -2 * Stab097 h (15 : Fin 24) (0 : Fin 24) := rfl
theorem v_15_24 (h : ℝ) : Stab097 h (15 : Fin 24) (0 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_15_24 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (15 : Fin 48) (24 : Fin 48) = 0 := by
  rw [ka_15_24, v_15_24]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_1_3 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (3 : Fin 48) = Rtab097 h (1 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem v_1_3 (h : ℝ) : Rtab097 h (1 : Fin 24) (3 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_1_3 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (1 : Fin 48) (3 : Fin 48) = 0 := by
  rw [ka_1_3, v_1_3]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_23_3 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (3 : Fin 48) = Rtab097 h (23 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem v_23_3 (h : ℝ) : Rtab097 h (23 : Fin 24) (3 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_23_3 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (23 : Fin 48) (3 : Fin 48) = 0 := by
  rw [ka_23_3, v_23_3]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_1_9 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (9 : Fin 48) = Rtab097 h (1 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem v_1_9 (h : ℝ) : Rtab097 h (1 : Fin 24) (9 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_1_9 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (1 : Fin 48) (9 : Fin 48) = 0 := by
  rw [ka_1_9, v_1_9]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_23_9 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (9 : Fin 48) = Rtab097 h (23 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem v_23_9 (h : ℝ) : Rtab097 h (23 : Fin 24) (9 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_23_9 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (23 : Fin 48) (9 : Fin 48) = 0 := by
  rw [ka_23_9, v_23_9]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_1_17 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (17 : Fin 48) = Rtab097 h (1 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem v_1_17 (h : ℝ) : Rtab097 h (1 : Fin 24) (17 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_1_17 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (1 : Fin 48) (17 : Fin 48) = 0 := by
  rw [ka_1_17, v_1_17]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_1_19 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (19 : Fin 48) = Rtab097 h (1 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem v_1_19 (h : ℝ) : Rtab097 h (1 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem k_1_19 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (1 : Fin 48) (19 : Fin 48) = 0 := by
  rw [ka_1_19, v_1_19]
  all_goals ring

theorem ka_23_17 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (17 : Fin 48) = Rtab097 h (23 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem v_23_17 (h : ℝ) : Rtab097 h (23 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem k_23_17 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (23 : Fin 48) (17 : Fin 48) = 0 := by
  rw [ka_23_17, v_23_17]
  all_goals ring

theorem ka_23_19 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (19 : Fin 48) = Rtab097 h (23 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem v_23_19 (h : ℝ) : Rtab097 h (23 : Fin 24) (19 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_23_19 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (23 : Fin 48) (19 : Fin 48) = 0 := by
  rw [ka_23_19, v_23_19]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_1_40 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (40 : Fin 48) = -2 * Stab097 h (1 : Fin 24) (16 : Fin 24) := rfl
theorem v_1_40 (h : ℝ) : Stab097 h (1 : Fin 24) (16 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_1_40 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (1 : Fin 48) (40 : Fin 48) = 0 := by
  rw [ka_1_40, v_1_40]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_1_44 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (44 : Fin 48) = -2 * Stab097 h (1 : Fin 24) (20 : Fin 24) := rfl
theorem v_1_44 (h : ℝ) : Stab097 h (1 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem k_1_44 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (1 : Fin 48) (44 : Fin 48) = 0 := by
  rw [ka_1_44, v_1_44]
  all_goals ring

theorem ka_23_40 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (40 : Fin 48) = -2 * Stab097 h (23 : Fin 24) (16 : Fin 24) := rfl
theorem v_23_40 (h : ℝ) : Stab097 h (23 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem k_23_40 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (23 : Fin 48) (40 : Fin 48) = 0 := by
  rw [ka_23_40, v_23_40]
  all_goals ring

theorem ka_23_44 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (44 : Fin 48) = -2 * Stab097 h (23 : Fin 24) (20 : Fin 24) := rfl
theorem v_23_44 (h : ℝ) : Stab097 h (23 : Fin 24) (20 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_23_44 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (23 : Fin 48) (44 : Fin 48) = 0 := by
  rw [ka_23_44, v_23_44]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_2_16 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (16 : Fin 48) = Rtab097 h (2 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem v_2_16 (h : ℝ) : Rtab097 h (2 : Fin 24) (16 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_2_16 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (2 : Fin 48) (16 : Fin 48) = 0 := by
  rw [ka_2_16, v_2_16]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_2_20 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (20 : Fin 48) = Rtab097 h (2 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem v_2_20 (h : ℝ) : Rtab097 h (2 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem k_2_20 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (2 : Fin 48) (20 : Fin 48) = 0 := by
  rw [ka_2_20, v_2_20]
  all_goals ring

theorem ka_22_16 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (16 : Fin 48) = Rtab097 h (22 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem v_22_16 (h : ℝ) : Rtab097 h (22 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem k_22_16 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (22 : Fin 48) (16 : Fin 48) = 0 := by
  rw [ka_22_16, v_22_16]
  all_goals ring

theorem ka_22_20 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (20 : Fin 48) = Rtab097 h (22 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem v_22_20 (h : ℝ) : Rtab097 h (22 : Fin 24) (20 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_22_20 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (22 : Fin 48) (20 : Fin 48) = 0 := by
  rw [ka_22_20, v_22_20]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_2_41 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (41 : Fin 48) = -2 * Stab097 h (2 : Fin 24) (17 : Fin 24) := rfl
theorem v_2_41 (h : ℝ) : Stab097 h (2 : Fin 24) (17 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_2_41 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (2 : Fin 48) (41 : Fin 48) = 0 := by
  rw [ka_2_41, v_2_41]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_2_43 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (43 : Fin 48) = -2 * Stab097 h (2 : Fin 24) (19 : Fin 24) := rfl
theorem v_2_43 (h : ℝ) : Stab097 h (2 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem k_2_43 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (2 : Fin 48) (43 : Fin 48) = 0 := by
  rw [ka_2_43, v_2_43]
  all_goals ring

theorem ka_22_41 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (41 : Fin 48) = -2 * Stab097 h (22 : Fin 24) (17 : Fin 24) := rfl
theorem v_22_41 (h : ℝ) : Stab097 h (22 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem k_22_41 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (22 : Fin 48) (41 : Fin 48) = 0 := by
  rw [ka_22_41, v_22_41]
  all_goals ring

theorem ka_22_43 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (43 : Fin 48) = -2 * Stab097 h (22 : Fin 24) (19 : Fin 24) := rfl
theorem v_22_43 (h : ℝ) : Stab097 h (22 : Fin 24) (19 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_22_43 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (22 : Fin 48) (43 : Fin 48) = 0 := by
  rw [ka_22_43, v_22_43]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_2_6 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (6 : Fin 48) = Rtab097 h (2 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem v_2_6 (h : ℝ) : Rtab097 h (2 : Fin 24) (6 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_2_6 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (2 : Fin 48) (6 : Fin 48) = 0 := by
  rw [ka_2_6, v_2_6]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_22_6 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (6 : Fin 48) = Rtab097 h (22 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem v_22_6 (h : ℝ) : Rtab097 h (22 : Fin 24) (6 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_22_6 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (22 : Fin 48) (6 : Fin 48) = 0 := by
  rw [ka_22_6, v_22_6]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_2_12 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (12 : Fin 48) = Rtab097 h (2 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem v_2_12 (h : ℝ) : Rtab097 h (2 : Fin 24) (12 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_2_12 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (2 : Fin 48) (12 : Fin 48) = 0 := by
  rw [ka_2_12, v_2_12]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_22_12 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (12 : Fin 48) = Rtab097 h (22 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem v_22_12 (h : ℝ) : Rtab097 h (22 : Fin 24) (12 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_22_12 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (22 : Fin 48) (12 : Fin 48) = 0 := by
  rw [ka_22_12, v_22_12]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_17_1 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (1 : Fin 48) = Rtab097 h (17 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_17_1 (h : ℝ) : Rtab097 h (17 : Fin 24) (1 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_17_1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (17 : Fin 48) (1 : Fin 48) = 0 := by
  rw [ka_17_1, v_17_1]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_17_23 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (23 : Fin 48) = Rtab097 h (17 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_17_23 (h : ℝ) : Rtab097 h (17 : Fin 24) (23 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_17_23 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (17 : Fin 48) (23 : Fin 48) = 0 := by
  rw [ka_17_23, v_17_23]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_19_1 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (1 : Fin 48) = Rtab097 h (19 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_19_1 (h : ℝ) : Rtab097 h (19 : Fin 24) (1 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_19_1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (19 : Fin 48) (1 : Fin 48) = 0 := by
  rw [ka_19_1, v_19_1]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_19_23 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (23 : Fin 48) = Rtab097 h (19 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_19_23 (h : ℝ) : Rtab097 h (19 : Fin 24) (23 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_19_23 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (19 : Fin 48) (23 : Fin 48) = 0 := by
  rw [ka_19_23, v_19_23]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_17_26 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (26 : Fin 48) = -2 * Stab097 h (17 : Fin 24) (2 : Fin 24) := rfl
theorem v_17_26 (h : ℝ) : Stab097 h (17 : Fin 24) (2 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_17_26 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (17 : Fin 48) (26 : Fin 48) = 0 := by
  rw [ka_17_26, v_17_26]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_17_46 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (46 : Fin 48) = -2 * Stab097 h (17 : Fin 24) (22 : Fin 24) := rfl
theorem v_17_46 (h : ℝ) : Stab097 h (17 : Fin 24) (22 : Fin 24) = 0 := rfl
theorem k_17_46 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (17 : Fin 48) (46 : Fin 48) = 0 := by
  rw [ka_17_46, v_17_46]
  all_goals ring

theorem ka_19_26 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (26 : Fin 48) = -2 * Stab097 h (19 : Fin 24) (2 : Fin 24) := rfl
theorem v_19_26 (h : ℝ) : Stab097 h (19 : Fin 24) (2 : Fin 24) = 0 := rfl
theorem k_19_26 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (19 : Fin 48) (26 : Fin 48) = 0 := by
  rw [ka_19_26, v_19_26]
  all_goals ring

theorem ka_19_46 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (46 : Fin 48) = -2 * Stab097 h (19 : Fin 24) (22 : Fin 24) := rfl
theorem v_19_46 (h : ℝ) : Stab097 h (19 : Fin 24) (22 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_19_46 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (19 : Fin 48) (46 : Fin 48) = 0 := by
  rw [ka_19_46, v_19_46]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_16_2 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (2 : Fin 48) = Rtab097 h (16 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_16_2 (h : ℝ) : Rtab097 h (16 : Fin 24) (2 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_16_2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (16 : Fin 48) (2 : Fin 48) = 0 := by
  rw [ka_16_2, v_16_2]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_16_22 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (22 : Fin 48) = Rtab097 h (16 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_16_22 (h : ℝ) : Rtab097 h (16 : Fin 24) (22 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_16_22 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (16 : Fin 48) (22 : Fin 48) = 0 := by
  rw [ka_16_22, v_16_22]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_20_2 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (2 : Fin 48) = Rtab097 h (20 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_20_2 (h : ℝ) : Rtab097 h (20 : Fin 24) (2 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_20_2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (20 : Fin 48) (2 : Fin 48) = 0 := by
  rw [ka_20_2, v_20_2]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_20_22 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (22 : Fin 48) = Rtab097 h (20 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_20_22 (h : ℝ) : Rtab097 h (20 : Fin 24) (22 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_20_22 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (20 : Fin 48) (22 : Fin 48) = 0 := by
  rw [ka_20_22, v_20_22]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_16_25 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (25 : Fin 48) = -2 * Stab097 h (16 : Fin 24) (1 : Fin 24) := rfl
theorem v_16_25 (h : ℝ) : Stab097 h (16 : Fin 24) (1 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_16_25 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (16 : Fin 48) (25 : Fin 48) = 0 := by
  rw [ka_16_25, v_16_25]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_16_47 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (47 : Fin 48) = -2 * Stab097 h (16 : Fin 24) (23 : Fin 24) := rfl
theorem v_16_47 (h : ℝ) : Stab097 h (16 : Fin 24) (23 : Fin 24) = 0 := rfl
theorem k_16_47 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (16 : Fin 48) (47 : Fin 48) = 0 := by
  rw [ka_16_47, v_16_47]
  all_goals ring

theorem ka_20_25 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (25 : Fin 48) = -2 * Stab097 h (20 : Fin 24) (1 : Fin 24) := rfl
theorem v_20_25 (h : ℝ) : Stab097 h (20 : Fin 24) (1 : Fin 24) = 0 := rfl
theorem k_20_25 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (20 : Fin 48) (25 : Fin 48) = 0 := by
  rw [ka_20_25, v_20_25]
  all_goals ring

theorem ka_20_47 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (47 : Fin 48) = -2 * Stab097 h (20 : Fin 24) (23 : Fin 24) := rfl
theorem v_20_47 (h : ℝ) : Stab097 h (20 : Fin 24) (23 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_20_47 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (20 : Fin 48) (47 : Fin 48) = 0 := by
  rw [ka_20_47, v_20_47]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_4_0 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (0 : Fin 48) = Rtab097 h (4 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_4_0 (h : ℝ) : Rtab097 h (4 : Fin 24) (0 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_4_0 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (4 : Fin 48) (0 : Fin 48) = 0 := by
  rw [ka_4_0, v_4_0]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_8_0 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (0 : Fin 48) = Rtab097 h (8 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_8_0 (h : ℝ) : Rtab097 h (8 : Fin 24) (0 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_8_0 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (8 : Fin 48) (0 : Fin 48) = 0 := by
  rw [ka_8_0, v_8_0]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_10_0 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (0 : Fin 48) = Rtab097 h (10 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_10_0 (h : ℝ) : Rtab097 h (10 : Fin 24) (0 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_10_0 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (10 : Fin 48) (0 : Fin 48) = 0 := by
  rw [ka_10_0, v_10_0]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_14_0 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (0 : Fin 48) = Rtab097 h (14 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_14_0 (h : ℝ) : Rtab097 h (14 : Fin 24) (0 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_14_0 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (14 : Fin 48) (0 : Fin 48) = 0 := by
  rw [ka_14_0, v_14_0]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_5_21 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (21 : Fin 48) = Rtab097 h (5 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_5_21 (h : ℝ) : Rtab097 h (5 : Fin 24) (21 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_5_21 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (5 : Fin 48) (21 : Fin 48) = 0 := by
  rw [ka_5_21, v_5_21]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_7_21 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (21 : Fin 48) = Rtab097 h (7 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_7_21 (h : ℝ) : Rtab097 h (7 : Fin 24) (21 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_7_21 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (7 : Fin 48) (21 : Fin 48) = 0 := by
  rw [ka_7_21, v_7_21]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_11_21 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (21 : Fin 48) = Rtab097 h (11 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_11_21 (h : ℝ) : Rtab097 h (11 : Fin 24) (21 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_11_21 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (11 : Fin 48) (21 : Fin 48) = 0 := by
  rw [ka_11_21, v_11_21]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_13_21 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (21 : Fin 48) = Rtab097 h (13 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_13_21 (h : ℝ) : Rtab097 h (13 : Fin 24) (21 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_13_21 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (13 : Fin 48) (21 : Fin 48) = 0 := by
  rw [ka_13_21, v_13_21]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_24_15 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (15 : Fin 48) = 2 * Stab097 h (0 : Fin 24) (15 : Fin 24) := rfl
theorem v_24_15 (h : ℝ) : Stab097 h (0 : Fin 24) (15 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_24_15 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (24 : Fin 48) (15 : Fin 48) = 0 := by
  rw [ka_24_15, v_24_15]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_24_28 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (28 : Fin 48) = Rtab097 h (0 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem v_24_28 (h : ℝ) : Rtab097 h (0 : Fin 24) (4 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_24_28 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (24 : Fin 48) (28 : Fin 48) = 0 := by
  rw [ka_24_28, v_24_28]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_24_32 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (32 : Fin 48) = Rtab097 h (0 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem v_24_32 (h : ℝ) : Rtab097 h (0 : Fin 24) (8 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_24_32 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (24 : Fin 48) (32 : Fin 48) = 0 := by
  rw [ka_24_32, v_24_32]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_24_34 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (34 : Fin 48) = Rtab097 h (0 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem v_24_34 (h : ℝ) : Rtab097 h (0 : Fin 24) (10 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_24_34 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (24 : Fin 48) (34 : Fin 48) = 0 := by
  rw [ka_24_34, v_24_34]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_24_38 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (38 : Fin 48) = Rtab097 h (0 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem v_24_38 (h : ℝ) : Rtab097 h (0 : Fin 24) (14 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_24_38 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (24 : Fin 48) (38 : Fin 48) = 0 := by
  rw [ka_24_38, v_24_38]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_45_18 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (18 : Fin 48) = 2 * Stab097 h (21 : Fin 24) (18 : Fin 24) := rfl
theorem v_45_18 (h : ℝ) : Stab097 h (21 : Fin 24) (18 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_45_18 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (45 : Fin 48) (18 : Fin 48) = 0 := by
  rw [ka_45_18, v_45_18]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_45_29 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (29 : Fin 48) = Rtab097 h (21 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem v_45_29 (h : ℝ) : Rtab097 h (21 : Fin 24) (5 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_45_29 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (45 : Fin 48) (29 : Fin 48) = 0 := by
  rw [ka_45_29, v_45_29]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_45_31 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (31 : Fin 48) = Rtab097 h (21 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem v_45_31 (h : ℝ) : Rtab097 h (21 : Fin 24) (7 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_45_31 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (45 : Fin 48) (31 : Fin 48) = 0 := by
  rw [ka_45_31, v_45_31]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_45_35 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (35 : Fin 48) = Rtab097 h (21 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem v_45_35 (h : ℝ) : Rtab097 h (21 : Fin 24) (11 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_45_35 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (45 : Fin 48) (35 : Fin 48) = 0 := by
  rw [ka_45_35, v_45_35]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_45_37 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (37 : Fin 48) = Rtab097 h (21 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem v_45_37 (h : ℝ) : Rtab097 h (21 : Fin 24) (13 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_45_37 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (45 : Fin 48) (37 : Fin 48) = 0 := by
  rw [ka_45_37, v_45_37]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_27_25 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (25 : Fin 48) = Rtab097 h (3 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_27_25 (h : ℝ) : Rtab097 h (3 : Fin 24) (1 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_27_25 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (27 : Fin 48) (25 : Fin 48) = 0 := by
  rw [ka_27_25, v_27_25]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_27_47 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (47 : Fin 48) = Rtab097 h (3 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_27_47 (h : ℝ) : Rtab097 h (3 : Fin 24) (23 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_27_47 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (27 : Fin 48) (47 : Fin 48) = 0 := by
  rw [ka_27_47, v_27_47]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_33_25 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (25 : Fin 48) = Rtab097 h (9 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_33_25 (h : ℝ) : Rtab097 h (9 : Fin 24) (1 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_33_25 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (33 : Fin 48) (25 : Fin 48) = 0 := by
  rw [ka_33_25, v_33_25]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_33_47 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (47 : Fin 48) = Rtab097 h (9 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_33_47 (h : ℝ) : Rtab097 h (9 : Fin 24) (23 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_33_47 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (33 : Fin 48) (47 : Fin 48) = 0 := by
  rw [ka_33_47, v_33_47]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_30_26 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (26 : Fin 48) = Rtab097 h (6 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_30_26 (h : ℝ) : Rtab097 h (6 : Fin 24) (2 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_30_26 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (30 : Fin 48) (26 : Fin 48) = 0 := by
  rw [ka_30_26, v_30_26]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_30_46 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (46 : Fin 48) = Rtab097 h (6 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_30_46 (h : ℝ) : Rtab097 h (6 : Fin 24) (22 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_30_46 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (30 : Fin 48) (46 : Fin 48) = 0 := by
  rw [ka_30_46, v_30_46]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_36_26 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (26 : Fin 48) = Rtab097 h (12 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_36_26 (h : ℝ) : Rtab097 h (12 : Fin 24) (2 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_36_26 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (36 : Fin 48) (26 : Fin 48) = 0 := by
  rw [ka_36_26, v_36_26]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_36_46 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (46 : Fin 48) = Rtab097 h (12 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_36_46 (h : ℝ) : Rtab097 h (12 : Fin 24) (22 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_36_46 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (36 : Fin 48) (46 : Fin 48) = 0 := by
  rw [ka_36_46, v_36_46]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_42_21 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (21 : Fin 48) = 2 * Stab097 h (18 : Fin 24) (21 : Fin 24) := rfl
theorem v_42_21 (h : ℝ) : Stab097 h (18 : Fin 24) (21 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_42_21 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (42 : Fin 48) (21 : Fin 48) = 0 := by
  rw [ka_42_21, v_42_21]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_42_24 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (24 : Fin 48) = Rtab097 h (18 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_42_24 (h : ℝ) : Rtab097 h (18 : Fin 24) (0 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_42_24 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (42 : Fin 48) (24 : Fin 48) = 0 := by
  rw [ka_42_24, v_42_24]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_39_0 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (0 : Fin 48) = 2 * Stab097 h (15 : Fin 24) (0 : Fin 24) := rfl
theorem v_39_0 (h : ℝ) : Stab097 h (15 : Fin 24) (0 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_39_0 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (39 : Fin 48) (0 : Fin 48) = 0 := by
  rw [ka_39_0, v_39_0]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_39_45 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (45 : Fin 48) = Rtab097 h (15 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_39_45 (h : ℝ) : Rtab097 h (15 : Fin 24) (21 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_39_45 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (39 : Fin 48) (45 : Fin 48) = 0 := by
  rw [ka_39_45, v_39_45]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_25_16 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (16 : Fin 48) = 2 * Stab097 h (1 : Fin 24) (16 : Fin 24) := rfl
theorem v_25_16 (h : ℝ) : Stab097 h (1 : Fin 24) (16 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_25_16 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (25 : Fin 48) (16 : Fin 48) = 0 := by
  rw [ka_25_16, v_25_16]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_25_20 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (20 : Fin 48) = 2 * Stab097 h (1 : Fin 24) (20 : Fin 24) := rfl
theorem v_25_20 (h : ℝ) : Stab097 h (1 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem k_25_20 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (25 : Fin 48) (20 : Fin 48) = 0 := by
  rw [ka_25_20, v_25_20]
  all_goals ring

theorem ka_47_16 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (16 : Fin 48) = 2 * Stab097 h (23 : Fin 24) (16 : Fin 24) := rfl
theorem v_47_16 (h : ℝ) : Stab097 h (23 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem k_47_16 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (47 : Fin 48) (16 : Fin 48) = 0 := by
  rw [ka_47_16, v_47_16]
  all_goals ring

theorem ka_47_20 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (20 : Fin 48) = 2 * Stab097 h (23 : Fin 24) (20 : Fin 24) := rfl
theorem v_47_20 (h : ℝ) : Stab097 h (23 : Fin 24) (20 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_47_20 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (47 : Fin 48) (20 : Fin 48) = 0 := by
  rw [ka_47_20, v_47_20]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_25_27 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (27 : Fin 48) = Rtab097 h (1 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem v_25_27 (h : ℝ) : Rtab097 h (1 : Fin 24) (3 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_25_27 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (25 : Fin 48) (27 : Fin 48) = 0 := by
  rw [ka_25_27, v_25_27]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_47_27 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (27 : Fin 48) = Rtab097 h (23 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem v_47_27 (h : ℝ) : Rtab097 h (23 : Fin 24) (3 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_47_27 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (47 : Fin 48) (27 : Fin 48) = 0 := by
  rw [ka_47_27, v_47_27]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_25_33 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (33 : Fin 48) = Rtab097 h (1 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem v_25_33 (h : ℝ) : Rtab097 h (1 : Fin 24) (9 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_25_33 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (25 : Fin 48) (33 : Fin 48) = 0 := by
  rw [ka_25_33, v_25_33]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_47_33 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (33 : Fin 48) = Rtab097 h (23 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem v_47_33 (h : ℝ) : Rtab097 h (23 : Fin 24) (9 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_47_33 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (47 : Fin 48) (33 : Fin 48) = 0 := by
  rw [ka_47_33, v_47_33]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_25_41 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (41 : Fin 48) = Rtab097 h (1 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem v_25_41 (h : ℝ) : Rtab097 h (1 : Fin 24) (17 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_25_41 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (25 : Fin 48) (41 : Fin 48) = 0 := by
  rw [ka_25_41, v_25_41]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_25_43 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (43 : Fin 48) = Rtab097 h (1 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem v_25_43 (h : ℝ) : Rtab097 h (1 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem k_25_43 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (25 : Fin 48) (43 : Fin 48) = 0 := by
  rw [ka_25_43, v_25_43]
  all_goals ring

theorem ka_47_41 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (41 : Fin 48) = Rtab097 h (23 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem v_47_41 (h : ℝ) : Rtab097 h (23 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem k_47_41 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (47 : Fin 48) (41 : Fin 48) = 0 := by
  rw [ka_47_41, v_47_41]
  all_goals ring

theorem ka_47_43 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (43 : Fin 48) = Rtab097 h (23 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem v_47_43 (h : ℝ) : Rtab097 h (23 : Fin 24) (19 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_47_43 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (47 : Fin 48) (43 : Fin 48) = 0 := by
  rw [ka_47_43, v_47_43]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_26_17 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (17 : Fin 48) = 2 * Stab097 h (2 : Fin 24) (17 : Fin 24) := rfl
theorem v_26_17 (h : ℝ) : Stab097 h (2 : Fin 24) (17 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_26_17 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (26 : Fin 48) (17 : Fin 48) = 0 := by
  rw [ka_26_17, v_26_17]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_26_19 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (19 : Fin 48) = 2 * Stab097 h (2 : Fin 24) (19 : Fin 24) := rfl
theorem v_26_19 (h : ℝ) : Stab097 h (2 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem k_26_19 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (26 : Fin 48) (19 : Fin 48) = 0 := by
  rw [ka_26_19, v_26_19]
  all_goals ring

theorem ka_46_17 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (17 : Fin 48) = 2 * Stab097 h (22 : Fin 24) (17 : Fin 24) := rfl
theorem v_46_17 (h : ℝ) : Stab097 h (22 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem k_46_17 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (46 : Fin 48) (17 : Fin 48) = 0 := by
  rw [ka_46_17, v_46_17]
  all_goals ring

theorem ka_46_19 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (19 : Fin 48) = 2 * Stab097 h (22 : Fin 24) (19 : Fin 24) := rfl
theorem v_46_19 (h : ℝ) : Stab097 h (22 : Fin 24) (19 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_46_19 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (46 : Fin 48) (19 : Fin 48) = 0 := by
  rw [ka_46_19, v_46_19]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_26_40 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (40 : Fin 48) = Rtab097 h (2 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem v_26_40 (h : ℝ) : Rtab097 h (2 : Fin 24) (16 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_26_40 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (26 : Fin 48) (40 : Fin 48) = 0 := by
  rw [ka_26_40, v_26_40]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_26_44 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (44 : Fin 48) = Rtab097 h (2 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem v_26_44 (h : ℝ) : Rtab097 h (2 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem k_26_44 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (26 : Fin 48) (44 : Fin 48) = 0 := by
  rw [ka_26_44, v_26_44]
  all_goals ring

theorem ka_46_40 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (40 : Fin 48) = Rtab097 h (22 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem v_46_40 (h : ℝ) : Rtab097 h (22 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem k_46_40 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (46 : Fin 48) (40 : Fin 48) = 0 := by
  rw [ka_46_40, v_46_40]
  all_goals ring

theorem ka_46_44 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (44 : Fin 48) = Rtab097 h (22 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem v_46_44 (h : ℝ) : Rtab097 h (22 : Fin 24) (20 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_46_44 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (46 : Fin 48) (44 : Fin 48) = 0 := by
  rw [ka_46_44, v_46_44]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_26_30 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (30 : Fin 48) = Rtab097 h (2 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem v_26_30 (h : ℝ) : Rtab097 h (2 : Fin 24) (6 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_26_30 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (26 : Fin 48) (30 : Fin 48) = 0 := by
  rw [ka_26_30, v_26_30]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_46_30 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (30 : Fin 48) = Rtab097 h (22 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem v_46_30 (h : ℝ) : Rtab097 h (22 : Fin 24) (6 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_46_30 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (46 : Fin 48) (30 : Fin 48) = 0 := by
  rw [ka_46_30, v_46_30]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_26_36 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (36 : Fin 48) = Rtab097 h (2 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem v_26_36 (h : ℝ) : Rtab097 h (2 : Fin 24) (12 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_26_36 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (26 : Fin 48) (36 : Fin 48) = 0 := by
  rw [ka_26_36, v_26_36]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_46_36 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (36 : Fin 48) = Rtab097 h (22 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem v_46_36 (h : ℝ) : Rtab097 h (22 : Fin 24) (12 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_46_36 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (46 : Fin 48) (36 : Fin 48) = 0 := by
  rw [ka_46_36, v_46_36]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_41_2 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (2 : Fin 48) = 2 * Stab097 h (17 : Fin 24) (2 : Fin 24) := rfl
theorem v_41_2 (h : ℝ) : Stab097 h (17 : Fin 24) (2 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_41_2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (41 : Fin 48) (2 : Fin 48) = 0 := by
  rw [ka_41_2, v_41_2]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_41_22 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (22 : Fin 48) = 2 * Stab097 h (17 : Fin 24) (22 : Fin 24) := rfl
theorem v_41_22 (h : ℝ) : Stab097 h (17 : Fin 24) (22 : Fin 24) = 0 := rfl
theorem k_41_22 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (41 : Fin 48) (22 : Fin 48) = 0 := by
  rw [ka_41_22, v_41_22]
  all_goals ring

theorem ka_43_2 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (2 : Fin 48) = 2 * Stab097 h (19 : Fin 24) (2 : Fin 24) := rfl
theorem v_43_2 (h : ℝ) : Stab097 h (19 : Fin 24) (2 : Fin 24) = 0 := rfl
theorem k_43_2 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (43 : Fin 48) (2 : Fin 48) = 0 := by
  rw [ka_43_2, v_43_2]
  all_goals ring

theorem ka_43_22 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (22 : Fin 48) = 2 * Stab097 h (19 : Fin 24) (22 : Fin 24) := rfl
theorem v_43_22 (h : ℝ) : Stab097 h (19 : Fin 24) (22 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_43_22 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (43 : Fin 48) (22 : Fin 48) = 0 := by
  rw [ka_43_22, v_43_22]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_41_25 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (25 : Fin 48) = Rtab097 h (17 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_41_25 (h : ℝ) : Rtab097 h (17 : Fin 24) (1 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_41_25 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (41 : Fin 48) (25 : Fin 48) = 0 := by
  rw [ka_41_25, v_41_25]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_41_47 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (47 : Fin 48) = Rtab097 h (17 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_41_47 (h : ℝ) : Rtab097 h (17 : Fin 24) (23 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_41_47 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (41 : Fin 48) (47 : Fin 48) = 0 := by
  rw [ka_41_47, v_41_47]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_43_25 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (25 : Fin 48) = Rtab097 h (19 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem v_43_25 (h : ℝ) : Rtab097 h (19 : Fin 24) (1 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_43_25 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (43 : Fin 48) (25 : Fin 48) = 0 := by
  rw [ka_43_25, v_43_25]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_43_47 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (47 : Fin 48) = Rtab097 h (19 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem v_43_47 (h : ℝ) : Rtab097 h (19 : Fin 24) (23 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_43_47 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (43 : Fin 48) (47 : Fin 48) = 0 := by
  rw [ka_43_47, v_43_47]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_40_1 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (1 : Fin 48) = 2 * Stab097 h (16 : Fin 24) (1 : Fin 24) := rfl
theorem v_40_1 (h : ℝ) : Stab097 h (16 : Fin 24) (1 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_40_1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (40 : Fin 48) (1 : Fin 48) = 0 := by
  rw [ka_40_1, v_40_1]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_40_23 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (23 : Fin 48) = 2 * Stab097 h (16 : Fin 24) (23 : Fin 24) := rfl
theorem v_40_23 (h : ℝ) : Stab097 h (16 : Fin 24) (23 : Fin 24) = 0 := rfl
theorem k_40_23 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (40 : Fin 48) (23 : Fin 48) = 0 := by
  rw [ka_40_23, v_40_23]
  all_goals ring

theorem ka_44_1 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (1 : Fin 48) = 2 * Stab097 h (20 : Fin 24) (1 : Fin 24) := rfl
theorem v_44_1 (h : ℝ) : Stab097 h (20 : Fin 24) (1 : Fin 24) = 0 := rfl
theorem k_44_1 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (44 : Fin 48) (1 : Fin 48) = 0 := by
  rw [ka_44_1, v_44_1]
  all_goals ring

theorem ka_44_23 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (23 : Fin 48) = 2 * Stab097 h (20 : Fin 24) (23 : Fin 24) := rfl
theorem v_44_23 (h : ℝ) : Stab097 h (20 : Fin 24) (23 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_44_23 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (44 : Fin 48) (23 : Fin 48) = 0 := by
  rw [ka_44_23, v_44_23]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_40_26 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (26 : Fin 48) = Rtab097 h (16 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_40_26 (h : ℝ) : Rtab097 h (16 : Fin 24) (2 : Fin 24) = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem k_40_26 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (40 : Fin 48) (26 : Fin 48) = 0 := by
  rw [ka_40_26, v_40_26]
  rw [e3n h h0 hp]; all_goals ring

theorem ka_40_46 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (46 : Fin 48) = Rtab097 h (16 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_40_46 (h : ℝ) : Rtab097 h (16 : Fin 24) (22 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem k_40_46 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (40 : Fin 48) (46 : Fin 48) = 0 := by
  rw [ka_40_46, v_40_46]
  rw [e4n h h0 hp]; all_goals ring

theorem ka_44_26 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (26 : Fin 48) = Rtab097 h (20 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem v_44_26 (h : ℝ) : Rtab097 h (20 : Fin 24) (2 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem k_44_26 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (44 : Fin 48) (26 : Fin 48) = 0 := by
  rw [ka_44_26, v_44_26]
  rw [e4 h h0 hp]; all_goals ring

theorem ka_44_46 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (46 : Fin 48) = Rtab097 h (20 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem v_44_46 (h : ℝ) : Rtab097 h (20 : Fin 24) (22 : Fin 24) = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem k_44_46 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (44 : Fin 48) (46 : Fin 48) = 0 := by
  rw [ka_44_46, v_44_46]
  rw [e3 h h0 hp]; all_goals ring

theorem ka_28_24 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (24 : Fin 48) = Rtab097 h (4 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_28_24 (h : ℝ) : Rtab097 h (4 : Fin 24) (0 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_28_24 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (28 : Fin 48) (24 : Fin 48) = 0 := by
  rw [ka_28_24, v_28_24]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_32_24 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (24 : Fin 48) = Rtab097 h (8 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_32_24 (h : ℝ) : Rtab097 h (8 : Fin 24) (0 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_32_24 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (32 : Fin 48) (24 : Fin 48) = 0 := by
  rw [ka_32_24, v_32_24]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_34_24 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (24 : Fin 48) = Rtab097 h (10 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_34_24 (h : ℝ) : Rtab097 h (10 : Fin 24) (0 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_34_24 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (34 : Fin 48) (24 : Fin 48) = 0 := by
  rw [ka_34_24, v_34_24]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_38_24 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (24 : Fin 48) = Rtab097 h (14 : Fin 24) (0 : Fin 24) + 0 := rfl
theorem v_38_24 (h : ℝ) : Rtab097 h (14 : Fin 24) (0 : Fin 24) = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := rfl
theorem k_38_24 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (38 : Fin 48) (24 : Fin 48) = 0 := by
  rw [ka_38_24, v_38_24]
  rw [e2 h h0 hp]; all_goals ring

theorem ka_29_45 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (45 : Fin 48) = Rtab097 h (5 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_29_45 (h : ℝ) : Rtab097 h (5 : Fin 24) (21 : Fin 24) = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := rfl
theorem k_29_45 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (29 : Fin 48) (45 : Fin 48) = 0 := by
  rw [ka_29_45, v_29_45]
  rw [e1 h h0 hp]; all_goals ring

theorem ka_31_45 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (45 : Fin 48) = Rtab097 h (7 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_31_45 (h : ℝ) : Rtab097 h (7 : Fin 24) (21 : Fin 24) = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := rfl
theorem k_31_45 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (31 : Fin 48) (45 : Fin 48) = 0 := by
  rw [ka_31_45, v_31_45]
  rw [e1n h h0 hp]; all_goals ring

theorem ka_35_45 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (45 : Fin 48) = Rtab097 h (11 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_35_45 (h : ℝ) : Rtab097 h (11 : Fin 24) (21 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_35_45 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (35 : Fin 48) (45 : Fin 48) = 0 := by
  rw [ka_35_45, v_35_45]
  rw [e2n h h0 hp]; all_goals ring

theorem ka_37_45 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (45 : Fin 48) = Rtab097 h (13 : Fin 24) (21 : Fin 24) + 0 := rfl
theorem v_37_45 (h : ℝ) : Rtab097 h (13 : Fin 24) (21 : Fin 24) = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := rfl
theorem k_37_45 (h : ℝ) (h0 : 0 < h) (hp : (0:ℝ) < 1 - h ^ 2) :
    KtabAsm097 h (37 : Fin 48) (45 : Fin 48) = 0 := by
  rw [ka_37_45, v_37_45]
  rw [e2n h h0 hp]; all_goals ring

/-! ### Column supports (restatements of the accepted 062 column lemmas). -/

theorem c_0 : column062 (0 : Fin 48) = fun i => if i = (0 : Fin 48) then (1 : ℝ) else 0 := column062_0
theorem c_1 : column062 (1 : Fin 48) = fun i => if i = (21 : Fin 48) then (1 : ℝ) else 0 := column062_1
theorem c_2 : column062 (2 : Fin 48) = fun i => if i = (3 : Fin 48) then (1 : ℝ) else 0 := column062_2
theorem c_3 : column062 (3 : Fin 48) = fun i => if i = (9 : Fin 48) then (1 : ℝ) else 0 := column062_3
theorem c_4 : column062 (4 : Fin 48) = fun i => if i = (6 : Fin 48) then (1 : ℝ) else 0 := column062_4
theorem c_5 : column062 (5 : Fin 48) = fun i => if i = (12 : Fin 48) then (1 : ℝ) else 0 := column062_5
theorem c_6 : column062 (6 : Fin 48) = fun i => if i = (18 : Fin 48) then (1 : ℝ) else 0 := column062_6
theorem c_7 : column062 (7 : Fin 48) = fun i => if i = (15 : Fin 48) then (1 : ℝ) else 0 := column062_7
theorem c_8 : column062 (8 : Fin 48) = fun i => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (1 : ℝ) else 0) := column062_8
theorem c_9 : column062 (9 : Fin 48) = fun i => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (-1 : ℝ) else 0) := column062_9
theorem c_10 : column062 (10 : Fin 48) = fun i => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (1 : ℝ) else 0) := column062_10
theorem c_11 : column062 (11 : Fin 48) = fun i => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (-1 : ℝ) else 0) := column062_11
theorem c_12 : column062 (12 : Fin 48) = fun i => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (-1 : ℝ) else 0) := column062_12
theorem c_13 : column062 (13 : Fin 48) = fun i => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (1 : ℝ) else 0) := column062_13
theorem c_14 : column062 (14 : Fin 48) = fun i => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (1 : ℝ) else 0) := column062_14
theorem c_15 : column062 (15 : Fin 48) = fun i => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (-1 : ℝ) else 0) := column062_15
theorem c_16 : column062 (16 : Fin 48) = fun i => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (1 : ℝ) else 0) := column062_16
theorem c_18 : column062 (18 : Fin 48) = fun i => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (-1 : ℝ) else 0) := column062_18
theorem c_20 : column062 (20 : Fin 48) = fun i => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (-1 : ℝ) else 0) := column062_20
theorem c_22 : column062 (22 : Fin 48) = fun i => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (1 : ℝ) else 0) := column062_22
theorem c_24 : column062 (24 : Fin 48) = fun i => if i = (24 : Fin 48) then (1 : ℝ) else 0 := column062_24
theorem c_25 : column062 (25 : Fin 48) = fun i => if i = (45 : Fin 48) then (1 : ℝ) else 0 := column062_25
theorem c_26 : column062 (26 : Fin 48) = fun i => if i = (27 : Fin 48) then (1 : ℝ) else 0 := column062_26
theorem c_27 : column062 (27 : Fin 48) = fun i => if i = (33 : Fin 48) then (1 : ℝ) else 0 := column062_27
theorem c_28 : column062 (28 : Fin 48) = fun i => if i = (30 : Fin 48) then (1 : ℝ) else 0 := column062_28
theorem c_29 : column062 (29 : Fin 48) = fun i => if i = (36 : Fin 48) then (1 : ℝ) else 0 := column062_29
theorem c_30 : column062 (30 : Fin 48) = fun i => if i = (42 : Fin 48) then (1 : ℝ) else 0 := column062_30
theorem c_31 : column062 (31 : Fin 48) = fun i => if i = (39 : Fin 48) then (1 : ℝ) else 0 := column062_31
theorem c_32 : column062 (32 : Fin 48) = fun i => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (1 : ℝ) else 0) := column062_32
theorem c_33 : column062 (33 : Fin 48) = fun i => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (-1 : ℝ) else 0) := column062_33
theorem c_34 : column062 (34 : Fin 48) = fun i => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (1 : ℝ) else 0) := column062_34
theorem c_35 : column062 (35 : Fin 48) = fun i => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (-1 : ℝ) else 0) := column062_35
theorem c_36 : column062 (36 : Fin 48) = fun i => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (-1 : ℝ) else 0) := column062_36
theorem c_37 : column062 (37 : Fin 48) = fun i => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (1 : ℝ) else 0) := column062_37
theorem c_38 : column062 (38 : Fin 48) = fun i => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (1 : ℝ) else 0) := column062_38
theorem c_39 : column062 (39 : Fin 48) = fun i => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (-1 : ℝ) else 0) := column062_39
theorem c_40 : column062 (40 : Fin 48) = fun i => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (1 : ℝ) else 0) := column062_40
theorem c_42 : column062 (42 : Fin 48) = fun i => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (-1 : ℝ) else 0) := column062_42
theorem c_44 : column062 (44 : Fin 48) = fun i => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (-1 : ℝ) else 0) := column062_44
theorem c_46 : column062 (46 : Fin 48) = fun i => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (1 : ℝ) else 0) := column062_46

/-! ### The 76 missing ordered cross-block identities. -/

theorem xz_0_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (0 : Fin 48) (16 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (0 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (by decide) c_0 c_16,
    k_0_4 h h0 hp, k_0_8 h h0 hp]
  all_goals ring

theorem xz_0_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (0 : Fin 48) (18 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (0 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (by decide) c_0 c_18,
    k_0_10 h h0 hp, k_0_14 h h0 hp]
  all_goals ring

theorem xz_0_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (0 : Fin 48) (31 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (0 : Fin 48) (39 : Fin 48) c_0 c_31, k_0_39 h h0 hp]
  all_goals ring

theorem xz_1_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (1 : Fin 48) (20 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (21 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (by decide) c_1 c_20,
    k_21_5 h h0 hp, k_21_7 h h0 hp]
  all_goals ring

theorem xz_1_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (1 : Fin 48) (22 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (21 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (by decide) c_1 c_22,
    k_21_11 h h0 hp, k_21_13 h h0 hp]
  all_goals ring

theorem xz_1_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (1 : Fin 48) (30 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (21 : Fin 48) (42 : Fin 48) c_1 c_30, k_21_42 h h0 hp]
  all_goals ring

theorem xz_2_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (2 : Fin 48) (8 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (3 : Fin 48) (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (by decide) c_2 c_8,
    k_3_1 h h0 hp, k_3_23 h h0 hp]
  all_goals ring

theorem xz_3_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (3 : Fin 48) (8 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (9 : Fin 48) (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (by decide) c_3 c_8,
    k_9_1 h h0 hp, k_9_23 h h0 hp]
  all_goals ring

theorem xz_4_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (4 : Fin 48) (11 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (6 : Fin 48) (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (by decide) c_4 c_11,
    k_6_2 h h0 hp, k_6_22 h h0 hp]
  all_goals ring

theorem xz_5_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (5 : Fin 48) (11 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (12 : Fin 48) (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (by decide) c_5 c_11,
    k_12_2 h h0 hp, k_12_22 h h0 hp]
  all_goals ring

theorem xz_6_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (6 : Fin 48) (0 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (18 : Fin 48) (0 : Fin 48) c_6 c_0, k_18_0 h h0 hp]
  all_goals ring

theorem xz_6_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (6 : Fin 48) (25 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (18 : Fin 48) (45 : Fin 48) c_6 c_25, k_18_45 h h0 hp]
  all_goals ring

theorem xz_7_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (7 : Fin 48) (1 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (15 : Fin 48) (21 : Fin 48) c_7 c_1, k_15_21 h h0 hp]
  all_goals ring

theorem xz_7_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (7 : Fin 48) (24 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (15 : Fin 48) (24 : Fin 48) c_7 c_24, k_15_24 h h0 hp]
  all_goals ring

theorem xz_8_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (8 : Fin 48) (2 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (3 : Fin 48) (by decide) c_8 c_2,
    k_1_3 h h0 hp, k_23_3 h h0 hp]
  all_goals ring

theorem xz_8_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (8 : Fin 48) (3 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (9 : Fin 48) (by decide) c_8 c_3,
    k_1_9 h h0 hp, k_23_9 h h0 hp]
  all_goals ring

theorem xz_8_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (8 : Fin 48) (12 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (17 : Fin 48) (19 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_8 c_12,
    k_1_17 h h0 hp, k_1_19 h h0 hp, k_23_17 h h0 hp, k_23_19 h h0 hp]
  all_goals ring

theorem xz_8_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (8 : Fin 48) (38 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_8 c_38,
    k_1_40 h h0 hp, k_1_44 h h0 hp, k_23_40 h h0 hp, k_23_44 h h0 hp]
  all_goals ring

theorem xz_9_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (9 : Fin 48) (13 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_9 c_13,
    k_1_17 h h0 hp, k_1_19 h h0 hp, k_23_17 h h0 hp, k_23_19 h h0 hp]
  all_goals ring

theorem xz_9_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (9 : Fin 48) (39 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (40 : Fin 48) (44 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_9 c_39,
    k_1_40 h h0 hp, k_1_44 h h0 hp, k_23_40 h h0 hp, k_23_44 h h0 hp]
  all_goals ring

theorem xz_10_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (10 : Fin 48) (15 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_10 c_15,
    k_2_16 h h0 hp, k_2_20 h h0 hp, k_22_16 h h0 hp, k_22_20 h h0 hp]
  all_goals ring

theorem xz_10_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (10 : Fin 48) (37 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (41 : Fin 48) (43 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_10 c_37,
    k_2_41 h h0 hp, k_2_43 h h0 hp, k_22_41 h h0 hp, k_22_43 h h0 hp]
  all_goals ring

theorem xz_11_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (11 : Fin 48) (4 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (6 : Fin 48) (by decide) c_11 c_4,
    k_2_6 h h0 hp, k_22_6 h h0 hp]
  all_goals ring

theorem xz_11_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (11 : Fin 48) (5 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (12 : Fin 48) (by decide) c_11 c_5,
    k_2_12 h h0 hp, k_22_12 h h0 hp]
  all_goals ring

theorem xz_11_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (11 : Fin 48) (14 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (16 : Fin 48) (20 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_11 c_14,
    k_2_16 h h0 hp, k_2_20 h h0 hp, k_22_16 h h0 hp, k_22_20 h h0 hp]
  all_goals ring

theorem xz_11_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (11 : Fin 48) (36 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_11 c_36,
    k_2_41 h h0 hp, k_2_43 h h0 hp, k_22_41 h h0 hp, k_22_43 h h0 hp]
  all_goals ring

theorem xz_12_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (12 : Fin 48) (8 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (1 : Fin 48) (23 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_12 c_8,
    k_17_1 h h0 hp, k_17_23 h h0 hp, k_19_1 h h0 hp, k_19_23 h h0 hp]
  all_goals ring

theorem xz_12_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (12 : Fin 48) (35 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_12 c_35,
    k_17_26 h h0 hp, k_17_46 h h0 hp, k_19_26 h h0 hp, k_19_46 h h0 hp]
  all_goals ring

theorem xz_13_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (13 : Fin 48) (9 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_13 c_9,
    k_17_1 h h0 hp, k_17_23 h h0 hp, k_19_1 h h0 hp, k_19_23 h h0 hp]
  all_goals ring

theorem xz_13_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (13 : Fin 48) (34 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (26 : Fin 48) (46 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_13 c_34,
    k_17_26 h h0 hp, k_17_46 h h0 hp, k_19_26 h h0 hp, k_19_46 h h0 hp]
  all_goals ring

theorem xz_14_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (14 : Fin 48) (11 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (2 : Fin 48) (22 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_14 c_11,
    k_16_2 h h0 hp, k_16_22 h h0 hp, k_20_2 h h0 hp, k_20_22 h h0 hp]
  all_goals ring

theorem xz_14_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (14 : Fin 48) (32 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_14 c_32,
    k_16_25 h h0 hp, k_16_47 h h0 hp, k_20_25 h h0 hp, k_20_47 h h0 hp]
  all_goals ring

theorem xz_15_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (15 : Fin 48) (10 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_15 c_10,
    k_16_2 h h0 hp, k_16_22 h h0 hp, k_20_2 h h0 hp, k_20_22 h h0 hp]
  all_goals ring

theorem xz_15_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (15 : Fin 48) (33 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (25 : Fin 48) (47 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_15 c_33,
    k_16_25 h h0 hp, k_16_47 h h0 hp, k_20_25 h h0 hp, k_20_47 h h0 hp]
  all_goals ring

theorem xz_16_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (16 : Fin 48) (0 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (0 : Fin 48) (by decide) c_16 c_0,
    k_4_0 h h0 hp, k_8_0 h h0 hp]
  all_goals ring

theorem xz_18_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (18 : Fin 48) (0 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (0 : Fin 48) (by decide) c_18 c_0,
    k_10_0 h h0 hp, k_14_0 h h0 hp]
  all_goals ring

theorem xz_20_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (20 : Fin 48) (1 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (21 : Fin 48) (by decide) c_20 c_1,
    k_5_21 h h0 hp, k_7_21 h h0 hp]
  all_goals ring

theorem xz_22_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (22 : Fin 48) (1 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (21 : Fin 48) (by decide) c_22 c_1,
    k_11_21 h h0 hp, k_13_21 h h0 hp]
  all_goals ring

theorem xz_24_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (24 : Fin 48) (7 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (24 : Fin 48) (15 : Fin 48) c_24 c_7, k_24_15 h h0 hp]
  all_goals ring

theorem xz_24_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (24 : Fin 48) (40 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (24 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (by decide) c_24 c_40,
    k_24_28 h h0 hp, k_24_32 h h0 hp]
  all_goals ring

theorem xz_24_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (24 : Fin 48) (42 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (24 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (by decide) c_24 c_42,
    k_24_34 h h0 hp, k_24_38 h h0 hp]
  all_goals ring

theorem xz_25_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (25 : Fin 48) (6 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (45 : Fin 48) (18 : Fin 48) c_25 c_6, k_45_18 h h0 hp]
  all_goals ring

theorem xz_25_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (25 : Fin 48) (44 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (45 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (by decide) c_25 c_44,
    k_45_29 h h0 hp, k_45_31 h h0 hp]
  all_goals ring

theorem xz_25_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (25 : Fin 48) (46 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (45 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (by decide) c_25 c_46,
    k_45_35 h h0 hp, k_45_37 h h0 hp]
  all_goals ring

theorem xz_26_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (26 : Fin 48) (32 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (27 : Fin 48) (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (by decide) c_26 c_32,
    k_27_25 h h0 hp, k_27_47 h h0 hp]
  all_goals ring

theorem xz_27_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (27 : Fin 48) (32 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (33 : Fin 48) (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (by decide) c_27 c_32,
    k_33_25 h h0 hp, k_33_47 h h0 hp]
  all_goals ring

theorem xz_28_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (28 : Fin 48) (35 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (30 : Fin 48) (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (by decide) c_28 c_35,
    k_30_26 h h0 hp, k_30_46 h h0 hp]
  all_goals ring

theorem xz_29_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (29 : Fin 48) (35 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_sp (KtabAsm097 h) _ _ (36 : Fin 48) (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (by decide) c_29 c_35,
    k_36_26 h h0 hp, k_36_46 h h0 hp]
  all_goals ring

theorem xz_30_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (30 : Fin 48) (1 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (42 : Fin 48) (21 : Fin 48) c_30 c_1, k_42_21 h h0 hp]
  all_goals ring

theorem xz_30_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (30 : Fin 48) (24 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (42 : Fin 48) (24 : Fin 48) c_30 c_24, k_42_24 h h0 hp]
  all_goals ring

theorem xz_31_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (31 : Fin 48) (0 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (39 : Fin 48) (0 : Fin 48) c_31 c_0, k_39_0 h h0 hp]
  all_goals ring

theorem xz_31_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (31 : Fin 48) (25 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ss (KtabAsm097 h) _ _ (39 : Fin 48) (45 : Fin 48) c_31 c_25, k_39_45 h h0 hp]
  all_goals ring

theorem xz_32_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (32 : Fin 48) (14 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_32 c_14,
    k_25_16 h h0 hp, k_25_20 h h0 hp, k_47_16 h h0 hp, k_47_20 h h0 hp]
  all_goals ring

theorem xz_32_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (32 : Fin 48) (26 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (27 : Fin 48) (by decide) c_32 c_26,
    k_25_27 h h0 hp, k_47_27 h h0 hp]
  all_goals ring

theorem xz_32_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (32 : Fin 48) (27 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (33 : Fin 48) (by decide) c_32 c_27,
    k_25_33 h h0 hp, k_47_33 h h0 hp]
  all_goals ring

theorem xz_32_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (32 : Fin 48) (36 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (41 : Fin 48) (43 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_32 c_36,
    k_25_41 h h0 hp, k_25_43 h h0 hp, k_47_41 h h0 hp, k_47_43 h h0 hp]
  all_goals ring

theorem xz_33_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (33 : Fin 48) (15 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (16 : Fin 48) (20 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_33 c_15,
    k_25_16 h h0 hp, k_25_20 h h0 hp, k_47_16 h h0 hp, k_47_20 h h0 hp]
  all_goals ring

theorem xz_33_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (33 : Fin 48) (37 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_33 c_37,
    k_25_41 h h0 hp, k_25_43 h h0 hp, k_47_41 h h0 hp, k_47_43 h h0 hp]
  all_goals ring

theorem xz_34_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (34 : Fin 48) (13 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (17 : Fin 48) (19 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_34 c_13,
    k_26_17 h h0 hp, k_26_19 h h0 hp, k_46_17 h h0 hp, k_46_19 h h0 hp]
  all_goals ring

theorem xz_34_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (34 : Fin 48) (39 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_34 c_39,
    k_26_40 h h0 hp, k_26_44 h h0 hp, k_46_40 h h0 hp, k_46_44 h h0 hp]
  all_goals ring

theorem xz_35_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (35 : Fin 48) (12 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_35 c_12,
    k_26_17 h h0 hp, k_26_19 h h0 hp, k_46_17 h h0 hp, k_46_19 h h0 hp]
  all_goals ring

theorem xz_35_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (35 : Fin 48) (28 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (30 : Fin 48) (by decide) c_35 c_28,
    k_26_30 h h0 hp, k_46_30 h h0 hp]
  all_goals ring

theorem xz_35_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (35 : Fin 48) (29 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (36 : Fin 48) (by decide) c_35 c_29,
    k_26_36 h h0 hp, k_46_36 h h0 hp]
  all_goals ring

theorem xz_35_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (35 : Fin 48) (38 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (40 : Fin 48) (44 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_35 c_38,
    k_26_40 h h0 hp, k_26_44 h h0 hp, k_46_40 h h0 hp, k_46_44 h h0 hp]
  all_goals ring

theorem xz_36_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (36 : Fin 48) (11 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_36 c_11,
    k_41_2 h h0 hp, k_41_22 h h0 hp, k_43_2 h h0 hp, k_43_22 h h0 hp]
  all_goals ring

theorem xz_36_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (36 : Fin 48) (32 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (25 : Fin 48) (47 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_36 c_32,
    k_41_25 h h0 hp, k_41_47 h h0 hp, k_43_25 h h0 hp, k_43_47 h h0 hp]
  all_goals ring

theorem xz_37_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (37 : Fin 48) (10 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (2 : Fin 48) (22 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_37 c_10,
    k_41_2 h h0 hp, k_41_22 h h0 hp, k_43_2 h h0 hp, k_43_22 h h0 hp]
  all_goals ring

theorem xz_37_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (37 : Fin 48) (33 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_37 c_33,
    k_41_25 h h0 hp, k_41_47 h h0 hp, k_43_25 h h0 hp, k_43_47 h h0 hp]
  all_goals ring

theorem xz_38_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (38 : Fin 48) (8 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) c_38 c_8,
    k_40_1 h h0 hp, k_40_23 h h0 hp, k_44_1 h h0 hp, k_44_23 h h0 hp]
  all_goals ring

theorem xz_38_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (38 : Fin 48) (35 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (26 : Fin 48) (46 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_38 c_35,
    k_40_26 h h0 hp, k_40_46 h h0 hp, k_44_26 h h0 hp, k_44_46 h h0 hp]
  all_goals ring

theorem xz_39_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (39 : Fin 48) (9 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (1 : Fin 48) (23 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) c_39 c_9,
    k_40_1 h h0 hp, k_40_23 h h0 hp, k_44_1 h h0 hp, k_44_23 h h0 hp]
  all_goals ring

theorem xz_39_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (39 : Fin 48) (34 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) c_39 c_34,
    k_40_26 h h0 hp, k_40_46 h h0 hp, k_44_26 h h0 hp, k_44_46 h h0 hp]
  all_goals ring

theorem xz_40_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (40 : Fin 48) (24 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (24 : Fin 48) (by decide) c_40 c_24,
    k_28_24 h h0 hp, k_32_24 h h0 hp]
  all_goals ring

theorem xz_42_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (42 : Fin 48) (24 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (24 : Fin 48) (by decide) c_42 c_24,
    k_34_24 h h0 hp, k_38_24 h h0 hp]
  all_goals ring

theorem xz_44_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (44 : Fin 48) (25 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (45 : Fin 48) (by decide) c_44 c_25,
    k_29_45 h h0 hp, k_31_45 h h0 hp]
  all_goals ring

theorem xz_46_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (46 : Fin 48) (25 : Fin 48) = 0 := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  rw [Kc_ps (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (45 : Fin 48) (by decide) c_46 c_25,
    k_35_45 h h0 hp, k_37_45 h h0 hp]
  all_goals ring

end KWFinite006
