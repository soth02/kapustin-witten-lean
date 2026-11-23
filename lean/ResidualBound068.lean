/-
Packet 068 lane C: uniform upper bound for the accepted residual form on 1/2 < h < 1.

The residual is already known nonnegative on the whole interior (`residual_nonneg063`),
so the absolute value is the form itself and only the UPPER bound is at issue.  The
singular pieces of `V1055` and of `lambda053` cancel only after assembly, which is
exactly what the accepted 062 rows record; this module reduces the target to an
entrywise bound on the assembled 062 coefficient matrix plus a fixed (h-free)
comparison of the 062 coordinates with the original ones.
-/
import D1CompactAdmission067
import ResidualSign063
import ResidualAssembly062

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWGlobal068

open KWMatrix062 KWCompact061 KWProjector054 KWResidual063

/-- Elementary discrete Cauchy-Schwarz on `Fin 48` (no extra Mathlib import). -/
theorem abs_sum_sq_le068 (y : Fin 48 → ℝ) :
    (∑ j : Fin 48, |y j|) ^ 2 ≤ 48 * sqNorm054 y := by
  have hexp : (∑ j : Fin 48, |y j|) ^ 2
      = ∑ i : Fin 48, ∑ j : Fin 48, |y i| * |y j| := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  rw [hexp]
  have hbd : ∀ i ∈ (Finset.univ : Finset (Fin 48)),
      ∑ j : Fin 48, |y i| * |y j| ≤ ∑ j : Fin 48, ((y i) ^ 2 / 2 + (y j) ^ 2 / 2) := by
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    nlinarith [sq_nonneg (|y i| - |y j|), sq_abs (y i), sq_abs (y j),
      abs_nonneg (y i), abs_nonneg (y j)]
  refine le_trans (Finset.sum_le_sum hbd) ?_
  have hrow : ∀ i : Fin 48, ∑ j : Fin 48, ((y i) ^ 2 / 2 + (y j) ^ 2 / 2)
      = 24 * (y i) ^ 2 + sqNorm054 y / 2 := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    simp only [sqNorm054]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 48))) => hrow i)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  simp only [sqNorm054]
  push_cast
  ring_nf
  exact le_refl _

/-- Generic form of the elementary discrete Cauchy-Schwarz bound. -/
theorem sq_sum_le068 (f : Fin 48 → ℝ) :
    (∑ j : Fin 48, f j) ^ 2 ≤ 48 * ∑ j : Fin 48, (f j) ^ 2 := by
  have hexp : (∑ j : Fin 48, f j) ^ 2
      = ∑ i : Fin 48, ∑ j : Fin 48, f i * f j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  rw [hexp]
  have hbd : ∀ i ∈ (Finset.univ : Finset (Fin 48)),
      ∑ j : Fin 48, f i * f j ≤ ∑ j : Fin 48, ((f i) ^ 2 / 2 + (f j) ^ 2 / 2) := by
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    nlinarith [sq_nonneg (f i - f j)]
  refine le_trans (Finset.sum_le_sum hbd) ?_
  have hrow : ∀ i : Fin 48, ∑ j : Fin 48, ((f i) ^ 2 / 2 + (f j) ^ 2 / 2)
      = 24 * (f i) ^ 2 + (∑ j : Fin 48, (f j) ^ 2) / 2 := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 48))) => hrow i)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring_nf
  exact le_refl _

/-- Every squared column norm of the accepted 062 coordinate map is at least one. -/
theorem one_le_gram068 : ∀ j : Fin 48, (1 : ℝ) ≤ gram062 j :=
  fin48_forall062 (P := fun j => (1 : ℝ) ≤ gram062 j)
    (by show (1:ℝ) ≤ gram062 0; norm_num [gram062_0])
    (by show (1:ℝ) ≤ gram062 1; norm_num [gram062_1])
    (by show (1:ℝ) ≤ gram062 2; norm_num [gram062_2])
    (by show (1:ℝ) ≤ gram062 3; norm_num [gram062_3])
    (by show (1:ℝ) ≤ gram062 4; norm_num [gram062_4])
    (by show (1:ℝ) ≤ gram062 5; norm_num [gram062_5])
    (by show (1:ℝ) ≤ gram062 6; norm_num [gram062_6])
    (by show (1:ℝ) ≤ gram062 7; norm_num [gram062_7])
    (by show (1:ℝ) ≤ gram062 8; norm_num [gram062_8])
    (by show (1:ℝ) ≤ gram062 9; norm_num [gram062_9])
    (by show (1:ℝ) ≤ gram062 10; norm_num [gram062_10])
    (by show (1:ℝ) ≤ gram062 11; norm_num [gram062_11])
    (by show (1:ℝ) ≤ gram062 12; norm_num [gram062_12])
    (by show (1:ℝ) ≤ gram062 13; norm_num [gram062_13])
    (by show (1:ℝ) ≤ gram062 14; norm_num [gram062_14])
    (by show (1:ℝ) ≤ gram062 15; norm_num [gram062_15])
    (by show (1:ℝ) ≤ gram062 16; norm_num [gram062_16])
    (by show (1:ℝ) ≤ gram062 17; norm_num [gram062_17])
    (by show (1:ℝ) ≤ gram062 18; norm_num [gram062_18])
    (by show (1:ℝ) ≤ gram062 19; norm_num [gram062_19])
    (by show (1:ℝ) ≤ gram062 20; norm_num [gram062_20])
    (by show (1:ℝ) ≤ gram062 21; norm_num [gram062_21])
    (by show (1:ℝ) ≤ gram062 22; norm_num [gram062_22])
    (by show (1:ℝ) ≤ gram062 23; norm_num [gram062_23])
    (by show (1:ℝ) ≤ gram062 24; norm_num [gram062_24])
    (by show (1:ℝ) ≤ gram062 25; norm_num [gram062_25])
    (by show (1:ℝ) ≤ gram062 26; norm_num [gram062_26])
    (by show (1:ℝ) ≤ gram062 27; norm_num [gram062_27])
    (by show (1:ℝ) ≤ gram062 28; norm_num [gram062_28])
    (by show (1:ℝ) ≤ gram062 29; norm_num [gram062_29])
    (by show (1:ℝ) ≤ gram062 30; norm_num [gram062_30])
    (by show (1:ℝ) ≤ gram062 31; norm_num [gram062_31])
    (by show (1:ℝ) ≤ gram062 32; norm_num [gram062_32])
    (by show (1:ℝ) ≤ gram062 33; norm_num [gram062_33])
    (by show (1:ℝ) ≤ gram062 34; norm_num [gram062_34])
    (by show (1:ℝ) ≤ gram062 35; norm_num [gram062_35])
    (by show (1:ℝ) ≤ gram062 36; norm_num [gram062_36])
    (by show (1:ℝ) ≤ gram062 37; norm_num [gram062_37])
    (by show (1:ℝ) ≤ gram062 38; norm_num [gram062_38])
    (by show (1:ℝ) ≤ gram062 39; norm_num [gram062_39])
    (by show (1:ℝ) ≤ gram062 40; norm_num [gram062_40])
    (by show (1:ℝ) ≤ gram062 41; norm_num [gram062_41])
    (by show (1:ℝ) ≤ gram062 42; norm_num [gram062_42])
    (by show (1:ℝ) ≤ gram062 43; norm_num [gram062_43])
    (by show (1:ℝ) ≤ gram062 44; norm_num [gram062_44])
    (by show (1:ℝ) ≤ gram062 45; norm_num [gram062_45])
    (by show (1:ℝ) ≤ gram062 46; norm_num [gram062_46])
    (by show (1:ℝ) ≤ gram062 47; norm_num [gram062_47])

/-- Every entry of the accepted 062 coordinate map has absolute value at most one. -/
theorem abs_column068 : ∀ j : Fin 48, ∀ i : Fin 48, |column062 j i| ≤ 1 :=
  fin48_forall062 (P := fun j => ∀ i : Fin 48, |column062 j i| ≤ 1)
    (fun i => by simp only [column062_0]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_1]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_2]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_3]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_4]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_5]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_6]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_7]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_8]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_9]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_10]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_11]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_12]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_13]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_14]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_15]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_16]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_17]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_18]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_19]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_20]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_21]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_22]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_23]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_24]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_25]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_26]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_27]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_28]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_29]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_30]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_31]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_32]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_33]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_34]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_35]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_36]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_37]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_38]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_39]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_40]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_41]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_42]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_43]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_44]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_45]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_46]; split_ifs <;> norm_num)
    (fun i => by simp only [column062_47]; split_ifs <;> norm_num)

/-- Fixed (height-free) comparison of the 062 coordinates with the original ones. -/
theorem coord_sqNorm_le068 (x : Fin 48 → ℝ) :
    sqNorm054 (toCoordinates062 x) ≤ 2304 * sqNorm054 x := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 48)),
      (toCoordinates062 x j) ^ 2 ≤ 48 * sqNorm054 x := by
    intro j _
    have hg : (1 : ℝ) ≤ gram062 j := one_le_gram068 j
    have hg2 : (1 : ℝ) ≤ (gram062 j) ^ 2 := by nlinarith
    have hstep1 : (toCoordinates062 x j) ^ 2
        ≤ (∑ i : Fin 48, column062 j i * x i) ^ 2 := by
      simp only [toCoordinates062, div_pow]
      exact div_le_self (sq_nonneg _) hg2
    have hstep2 : (∑ i : Fin 48, column062 j i * x i) ^ 2
        ≤ 48 * ∑ i : Fin 48, (column062 j i * x i) ^ 2 :=
      sq_sum_le068 (fun i => column062 j i * x i)
    have hstep3 : ∑ i : Fin 48, (column062 j i * x i) ^ 2 ≤ sqNorm054 x := by
      simp only [sqNorm054]
      refine Finset.sum_le_sum ?_
      intro i _
      have hc : (column062 j i) ^ 2 ≤ 1 := by
        nlinarith [abs_column068 j i, abs_nonneg (column062 j i), sq_abs (column062 j i)]
      nlinarith [sq_nonneg (x i)]
    nlinarith [hstep1, hstep2, hstep3]
  have hsum : sqNorm054 (toCoordinates062 x) ≤ ∑ _j : Fin 48, 48 * sqNorm054 x := by
    simp only [sqNorm054]
    exact Finset.sum_le_sum hterm
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_refl _

/-- Reduction of the lane-C target to a finite explicit list of per-entry bounds:
`A h i j` are the assembled 062 row coefficients (bounded uniformly by `M` on the
interval, after the removable `sCurve061 h ^ 2` factors cancel), and `K` compares the
062 coordinates with the original ones.  No premise of the target is weakened: `x`
ranges over all original 48-vectors and `C = 48 * M * K` depends on neither `h` nor `x`. -/
theorem residual_bound_of_entries068
    (A : ℝ → Fin 48 → Fin 48 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ h : ℝ, 1/2 < h → h < 1 → ∀ i j : Fin 48, |A h i j| ≤ M)
    (hrow : ∀ h : ℝ, 1/2 < h → h < 1 → ∀ (i : Fin 48) (y : Fin 48 → ℝ),
        rowFun062 h i y = ∑ j : Fin 48, A h i j * y j)
    (K : ℝ) (hK : 0 ≤ K)
    (hcoord : ∀ x : Fin 48 → ℝ, sqNorm054 (toCoordinates062 x) ≤ K * sqNorm054 x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 1/2 < h → h < 1 → ∀ x : Fin 48 → ℝ,
      |KWCompact061.residualForm061 h x| ≤ C * KWProjector054.sqNorm054 x := by
  refine ⟨48 * M * K, by positivity, ?_⟩
  intro h hh0 hh1 x
  have h0 : (0 : ℝ) < h := lt_trans (by norm_num) hh0
  have hnn : 0 ≤ residualForm061 h x := residual_nonneg063 h h0 hh1 x
  rw [abs_of_nonneg hnn]
  obtain ⟨y, hy⟩ : ∃ y : Fin 48 → ℝ, y = toCoordinates062 x := ⟨_, rfl⟩
  have hx : toOriginal062 y = x := by rw [hy]; exact toOriginal_toCoordinates062 x
  have hc : sqNorm054 y ≤ K * sqNorm054 x := by rw [hy]; exact hcoord x
  have hexp : residualForm061 h x = ∑ i : Fin 48, y i * rowFun062 h i y := by
    rw [← hx]; exact residualForm_toOriginal062 h y
  have hTnn : 0 ≤ ∑ j : Fin 48, |y j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hT : ∀ i : Fin 48, |rowFun062 h i y| ≤ M * ∑ j : Fin 48, |y j| := by
    intro i
    rw [hrow h hh0 hh1 i y, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA h hh0 hh1 i j) (abs_nonneg _)
  have hstep : residualForm061 h x
      ≤ (∑ j : Fin 48, |y j|) * (M * ∑ j : Fin 48, |y j|) := by
    rw [hexp]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 48)),
        y i * rowFun062 h i y ≤ |y i| * (M * ∑ j : Fin 48, |y j|) := by
      intro i _
      calc y i * rowFun062 h i y ≤ |y i * rowFun062 h i y| := le_abs_self _
        _ = |y i| * |rowFun062 h i y| := abs_mul _ _
        _ ≤ |y i| * (M * ∑ j : Fin 48, |y j|) :=
            mul_le_mul_of_nonneg_left (hT i) (abs_nonneg _)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
  have hcs : (∑ j : Fin 48, |y j|) ^ 2 ≤ 48 * sqNorm054 y := abs_sum_sq_le068 y
  have hfin : M * ((∑ j : Fin 48, |y j|) ^ 2) ≤ M * (48 * (K * sqNorm054 x)) := by
    refine mul_le_mul_of_nonneg_left (le_trans hcs ?_) hM
    have : (48 : ℝ) * sqNorm054 y ≤ 48 * (K * sqNorm054 x) := by linarith
    exact this
  calc residualForm061 h x
      ≤ (∑ j : Fin 48, |y j|) * (M * ∑ j : Fin 48, |y j|) := hstep
    _ = M * ((∑ j : Fin 48, |y j|) ^ 2) := by ring
    _ ≤ M * (48 * (K * sqNorm054 x)) := hfin
    _ = 48 * M * K * sqNorm054 x := by ring

/-- Lane-C reduction with the coordinate comparison DISCHARGED: only the entrywise
bound on the assembled 062 residual matrix remains. -/
theorem residual_bound_of_entries068' (A : ℝ → Fin 48 → Fin 48 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ h : ℝ, 1/2 < h → h < 1 → ∀ i j : Fin 48, |A h i j| ≤ M)
    (hrow : ∀ h : ℝ, 1/2 < h → h < 1 → ∀ (i : Fin 48) (y : Fin 48 → ℝ),
        rowFun062 h i y = ∑ j : Fin 48, A h i j * y j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 1/2 < h → h < 1 → ∀ x : Fin 48 → ℝ,
      |KWCompact061.residualForm061 h x| ≤ C * KWProjector054.sqNorm054 x :=
  residual_bound_of_entries068 A M hM hA hrow 2304 (by norm_num) coord_sqNorm_le068

/-- PRIMARY LANE-C REDUCTION.  With the coordinate comparison already discharged
(`coord_sqNorm_le068`), the target follows from a single finite family of per-row
bounds on the accepted 062 rows, uniform in `1/2 < h < 1`.  No premise of the target
is weakened: `x` ranges over all original 48-vectors and `C = 110592 * M` depends on
neither `h` nor `x`. -/
theorem residual_bound_of_row_bounds068 (M : ℝ) (hM : 0 ≤ M)
    (hrowb : ∀ h : ℝ, 1/2 < h → h < 1 → ∀ (i : Fin 48) (y : Fin 48 → ℝ),
        |rowFun062 h i y| ≤ M * ∑ j : Fin 48, |y j|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 1/2 < h → h < 1 → ∀ x : Fin 48 → ℝ,
      |KWCompact061.residualForm061 h x| ≤ C * KWProjector054.sqNorm054 x := by
  refine ⟨48 * M * 2304, by positivity, ?_⟩
  intro h hh0 hh1 x
  have h0 : (0 : ℝ) < h := lt_trans (by norm_num) hh0
  have hnn : 0 ≤ residualForm061 h x := residual_nonneg063 h h0 hh1 x
  rw [abs_of_nonneg hnn]
  obtain ⟨y, hy⟩ : ∃ y : Fin 48 → ℝ, y = toCoordinates062 x := ⟨_, rfl⟩
  have hx : toOriginal062 y = x := by rw [hy]; exact toOriginal_toCoordinates062 x
  have hc : sqNorm054 y ≤ 2304 * sqNorm054 x := by rw [hy]; exact coord_sqNorm_le068 x
  have hexp : residualForm061 h x = ∑ i : Fin 48, y i * rowFun062 h i y := by
    rw [← hx]; exact residualForm_toOriginal062 h y
  have hstep : residualForm061 h x
      ≤ (∑ j : Fin 48, |y j|) * (M * ∑ j : Fin 48, |y j|) := by
    rw [hexp]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 48)),
        y i * rowFun062 h i y ≤ |y i| * (M * ∑ j : Fin 48, |y j|) := by
      intro i _
      calc y i * rowFun062 h i y ≤ |y i * rowFun062 h i y| := le_abs_self _
        _ = |y i| * |rowFun062 h i y| := abs_mul _ _
        _ ≤ |y i| * (M * ∑ j : Fin 48, |y j|) :=
            mul_le_mul_of_nonneg_left (hrowb h hh0 hh1 i y) (abs_nonneg _)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
  have hcs : (∑ j : Fin 48, |y j|) ^ 2 ≤ 48 * sqNorm054 y := abs_sum_sq_le068 y
  have hfin : M * ((∑ j : Fin 48, |y j|) ^ 2) ≤ M * (48 * (2304 * sqNorm054 x)) := by
    refine mul_le_mul_of_nonneg_left (le_trans hcs ?_) hM
    linarith
  calc residualForm061 h x
      ≤ (∑ j : Fin 48, |y j|) * (M * ∑ j : Fin 48, |y j|) := hstep
    _ = M * ((∑ j : Fin 48, |y j|) ^ 2) := by ring
    _ ≤ M * (48 * (2304 * sqNorm054 x)) := hfin
    _ = 48 * M * 2304 * sqNorm054 x := by ring

/-! ### Plan control PI-003/016/022: the removable factor in row 17.

The `y 19` coefficient of the accepted row 17 is singular as written
(`(-8h^3 s + 8h^5 s)/(h^2 s^2)`); on the interior it equals `-8 h s`, and at the
control height `h = 3/5` (so `s = 4/5`) it equals `-96/25`. -/

theorem sCurve061_control068 : sCurve061 (3/5) = 4/5 := by
  have e : (1 : ℝ) - (3/5 : ℝ) ^ 2 = (4/5 : ℝ) ^ 2 := by norm_num
  simp only [sCurve061, e]
  exact Real.sqrt_sq (by norm_num)

/-- The removable `sCurve061 h ^ 2` factor of the row-17 coefficient cancels on the
interior; this is the cancellation that makes the uniform bound possible at all. -/
theorem row17_coeff068 (h : ℝ) (hh0 : 1/2 < h) (hh1 : h < 1) :
    ((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1)
      / (h ^ 2 * sCurve061 h ^ 2) = -8 * h * sCurve061 h := by
  have h0 : (0 : ℝ) < h := lt_trans (by norm_num) hh0
  have hs : 0 < sCurve061 h := sCurve061_pos h0 hh1
  have hsq : sCurve061 h ^ 2 = 1 - h ^ 2 := sCurve061_sq h0 hh1
  rw [div_eq_iff (by positivity)]
  linear_combination (8 * h ^ 3 * sCurve061 h) * hsq

/-- Control value: the row-17 `y 19` coefficient at the control height is `-96/25`. -/
theorem row17_coeff_control068 :
    ((-8 : ℝ) * (3/5 : ℝ) ^ 3 * sCurve061 (3/5) ^ 1
        + (8 : ℝ) * (3/5 : ℝ) ^ 5 * sCurve061 (3/5) ^ 1)
      / ((3/5 : ℝ) ^ 2 * sCurve061 (3/5) ^ 2) = -96/25 := by
  rw [row17_coeff068 (3/5) (by norm_num) (by norm_num), sCurve061_control068]
  norm_num

/-- The row-17 `y 19` coefficient is bounded by `8` uniformly on the interval. -/
theorem row17_coeff_bound068 (h : ℝ) (hh0 : 1/2 < h) (hh1 : h < 1) :
    |((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1)
      / (h ^ 2 * sCurve061 h ^ 2)| ≤ 8 := by
  have h0 : (0 : ℝ) < h := lt_trans (by norm_num) hh0
  have hs : 0 < sCurve061 h := sCurve061_pos h0 hh1
  have hsq : sCurve061 h ^ 2 = 1 - h ^ 2 := sCurve061_sq h0 hh1
  have hs1 : sCurve061 h ≤ 1 := by nlinarith
  rw [row17_coeff068 h hh0 hh1, abs_le]
  constructor <;> nlinarith [hs.le, h0.le, hh1.le, hs1, mul_pos h0 hs]

/-! ### Per-row bound helpers. -/

theorem single_le_sum068 (y : Fin 48 → ℝ) (a : Fin 48) : |y a| ≤ ∑ j : Fin 48, |y j| :=
  Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg (y j)) (Finset.mem_univ a)

theorem divb068 {N D M : ℝ} (hD : 0 < D) (h1 : |N| ≤ M * D) : |N / D| ≤ M := by
  rw [abs_div, abs_of_pos hD, div_eq_mul_inv]
  have hinv : (0 : ℝ) < D⁻¹ := inv_pos.mpr hD
  calc |N| * D⁻¹ ≤ (M * D) * D⁻¹ := mul_le_mul_of_nonneg_right h1 hinv.le
    _ = M := by field_simp

theorem mulb068 {c M : ℝ} (hc : |c| ≤ M) (y : Fin 48 → ℝ) (a : Fin 48) :
    |c * y a| ≤ M * ∑ j : Fin 48, |y j| := by
  rw [abs_mul]
  have hM : (0 : ℝ) ≤ M := le_trans (abs_nonneg c) hc
  calc |c| * |y a| ≤ M * |y a| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ M * ∑ j : Fin 48, |y j| := mul_le_mul_of_nonneg_left (single_le_sum068 y a) hM

theorem addb068 {a b M1 M2 T : ℝ} (h1 : |a| ≤ M1 * T) (h2 : |b| ≤ M2 * T) :
    |a + b| ≤ (M1 + M2) * T := by
  calc |a + b| ≤ |a| + |b| := abs_add a b
    _ ≤ M1 * T + M2 * T := add_le_add h1 h2
    _ = (M1 + M2) * T := by ring
/-- Worked row 0 (ordinary `/ h^2` coefficients). -/
theorem rowb068_0 (h : ℝ) (hh0 : 1/2 < h) (hh1 : h < 1) (y : Fin 48 → ℝ) :
    |rowFun062 h 0 y| ≤ 3200 * ∑ j : Fin 48, |y j| := by
  have h0 : (0 : ℝ) < h := lt_trans (by norm_num) hh0
  have hq : (1 : ℝ)/4 < h ^ 2 := by nlinarith
  have hh2 : h ^ 2 < 1 := by nlinarith
  have hh4 : h ^ 4 < 1 := by nlinarith
  have hTnn : (0 : ℝ) ≤ ∑ j : Fin 48, |y j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  simp only [rowFun062]
  rw [row062_0 h h0 hh1 y]
  refine le_trans (addb068
      (mulb068 (M := 400) (divb068 (by positivity)
        (by rw [abs_le]; constructor <;> nlinarith [hq, hh2, hh4])) y 0)
      (mulb068 (M := 400) (by rw [abs_le]; constructor <;> norm_num) y 25)) ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) hTnn

/-- Worked row 17 (contains the singular `/ (h^2 * sCurve061 h ^ 2)` coefficient). -/
theorem rowb068_17 (h : ℝ) (hh0 : 1/2 < h) (hh1 : h < 1) (y : Fin 48 → ℝ) :
    |rowFun062 h 17 y| ≤ 3200 * ∑ j : Fin 48, |y j| := by
  have h0 : (0 : ℝ) < h := lt_trans (by norm_num) hh0
  have hq : (1 : ℝ)/4 < h ^ 2 := by nlinarith
  have hh2 : h ^ 2 < 1 := by nlinarith
  have hh4 : h ^ 4 < 1 := by nlinarith
  have hTnn : (0 : ℝ) ≤ ∑ j : Fin 48, |y j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hsing : |((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1)
      / (h ^ 2 * sCurve061 h ^ 2)| ≤ 400 :=
    le_trans (row17_coeff_bound068 h hh0 hh1) (by norm_num)
  simp only [rowFun062]
  rw [row062_17 h h0 hh1 y]
  refine le_trans (addb068 (addb068
      (mulb068 (M := 400) (divb068 (by positivity)
        (by rw [abs_le]; constructor <;> nlinarith [hq, hh2, hh4])) y 17)
      (mulb068 (M := 400) hsing y 19))
      (mulb068 (M := 400) (by rw [abs_le]; constructor <;> norm_num) y 45)) ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) hTnn

end KWGlobal068

#print axioms KWGlobal068.residual_bound_of_entries068
#print axioms KWGlobal068.coord_sqNorm_le068
#print axioms KWGlobal068.residual_bound_of_entries068'
#print axioms KWGlobal068.residual_bound_of_row_bounds068
#print axioms KWGlobal068.row17_coeff_control068
#print axioms KWGlobal068.row17_coeff_bound068
#print axioms KWGlobal068.rowb068_0
#print axioms KWGlobal068.rowb068_17
