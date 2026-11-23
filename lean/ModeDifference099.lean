/-
Packet 099 lane C -- the EXACT winding-family difference.

Everything below is proved about the frozen `KWUniform099` family and the
ACTUAL reviewed-096 objects `KWPhysK2096.Kphys2_096` / `physForm096`.
No new matrix is defined here; only identities between the frozen ones.
-/
import UniformData099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWModeDiff099

open Finset

/-! ### Index facts about the half-index map -/

lemma half_val (a : Fin 48) : (KWPhysK2096.half096 a).val = a.val % 24 := by
  simp only [KWPhysK2096.half096]

lemma half_eq_lo {a b : Fin 48} (ha : a.val < 24) (hb : b.val < 24)
    (h : KWPhysK2096.half096 a = KWPhysK2096.half096 b) : a = b := by
  have hv : a.val % 24 = b.val % 24 := by rw [← half_val a, ← half_val b, h]
  exact Fin.ext (by omega)

lemma half_eq_hi {a b : Fin 48} (ha : ¬ a.val < 24) (hb : ¬ b.val < 24)
    (h : KWPhysK2096.half096 a = KWPhysK2096.half096 b) : a = b := by
  have hv : a.val % 24 = b.val % 24 := by rw [← half_val a, ← half_val b, h]
  have h1 : a.val < 48 := a.isLt
  have h2 : b.val < 48 := b.isLt
  exact Fin.ext (by omega)

lemma half_castAdd (i : Fin 24) : KWPhysK2096.half096 (Fin.castAdd 24 i) = i := by
  have hv : (Fin.castAdd 24 i : Fin 48).val = i.val := rfl
  have hi : i.val < 24 := i.isLt
  refine Fin.ext ?_
  rw [half_val, hv]
  omega

lemma half_natAdd (i : Fin 24) : KWPhysK2096.half096 (Fin.natAdd 24 i) = i := by
  have hv : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
  have hi : i.val < 24 := i.isLt
  refine Fin.ext ?_
  rw [half_val, hv]
  omega

/-- The `48 = 24 + 24` block split of a `Fin 48` sum. -/
lemma sum48_split (f : Fin 48 → ℝ) :
    ∑ b : Fin 48, f b
      = (∑ i : Fin 24, f (Fin.castAdd 24 i)) + ∑ i : Fin 24, f (Fin.natAdd 24 i) :=
  Fin.sum_univ_add (a := 24) (b := 24) f

/-! ### (C1) the `n = 2` member is the ACTUAL reviewed-096 matrix -/

lemma diagN_two (h : ℝ) (i j : Fin 24) :
    KWUniform099.diagN099 2 h i j = KWPhysK2096.Rd096 h i j := by
  unfold KWUniform099.diagN099 KWPhysK2096.Rd096
  have h4 : ((2 : ℝ) ^ 2) = 4 := by norm_num
  rw [h4]

theorem KphysN_two (h : ℝ) (a b : Fin 48) :
    KWUniform099.KphysN099 2 h a b = KWPhysK2096.Kphys2_096 h a b := by
  unfold KWUniform099.KphysN099 KWPhysK2096.Kphys2_096
  split_ifs
  · exact diagN_two h _ _
  · rfl
  · rfl
  · exact diagN_two h _ _

theorem physFormN_two (h : ℝ) (z : Fin 48 → ℝ) :
    KWUniform099.physFormN099 2 h z = KWPhysK2096.physForm096 h z := by
  unfold KWUniform099.physFormN099 KWPhysK2096.physForm096
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [KphysN_two]

/-! ### (C2) the exact family difference -/

/-- The entrywise family law: the winding parameter enters only through a
diagonal `(n^2-4)/p` shift and an `(n-2)`-multiple of the pure coupling `Q099`. -/
theorem KphysN_entry (n h : ℝ) (a b : Fin 48) :
    KWUniform099.KphysN099 n h a b
      = KWPhysK2096.Kphys2_096 h a b
        + (if a = b then (n ^ 2 - 4) / KWPhysK2096.p096 h else 0)
        + (n - 2) * KWUniform099.Q099 h a b := by
  by_cases ha : a.val < 24
  · by_cases hb : b.val < 24
    · by_cases hab : a = b
      · have hAB : KWPhysK2096.half096 a = KWPhysK2096.half096 b := congrArg _ hab
        simp only [KWUniform099.KphysN099, KWPhysK2096.Kphys2_096, KWUniform099.Q099,
          KWUniform099.diagN099, KWPhysK2096.Rd096, if_pos ha, if_pos hb, if_pos hab,
          if_pos hAB]
        ring
      · have hAB : ¬ KWPhysK2096.half096 a = KWPhysK2096.half096 b :=
          fun hh => hab (half_eq_lo ha hb hh)
        simp only [KWUniform099.KphysN099, KWPhysK2096.Kphys2_096, KWUniform099.Q099,
          KWUniform099.diagN099, KWPhysK2096.Rd096, if_pos ha, if_pos hb, if_neg hab,
          if_neg hAB]
        ring
    · have hab : ¬ a = b := by
        intro hh; rw [hh] at ha; exact hb ha
      simp only [KWUniform099.KphysN099, KWPhysK2096.Kphys2_096, KWUniform099.Q099,
        if_pos ha, if_neg hb, if_neg hab]
      ring
  · by_cases hb : b.val < 24
    · have hab : ¬ a = b := by
        intro hh; rw [hh] at ha; exact ha hb
      simp only [KWUniform099.KphysN099, KWPhysK2096.Kphys2_096, KWUniform099.Q099,
        if_neg ha, if_pos hb, if_neg hab]
      ring
    · by_cases hab : a = b
      · have hAB : KWPhysK2096.half096 a = KWPhysK2096.half096 b := congrArg _ hab
        simp only [KWUniform099.KphysN099, KWPhysK2096.Kphys2_096, KWUniform099.Q099,
          KWUniform099.diagN099, KWPhysK2096.Rd096, if_neg ha, if_neg hb, if_pos hab,
          if_pos hAB]
        ring
      · have hAB : ¬ KWPhysK2096.half096 a = KWPhysK2096.half096 b :=
          fun hh => hab (half_eq_hi ha hb hh)
        simp only [KWUniform099.KphysN099, KWPhysK2096.Kphys2_096, KWUniform099.Q099,
          KWUniform099.diagN099, KWPhysK2096.Rd096, if_neg ha, if_neg hb, if_neg hab,
          if_neg hAB]
        ring

/-- The diagonal shift contributes exactly `c * (z a)^2` in the `a`-th row. -/
lemma row_diag_shift (c : ℝ) (z : Fin 48 → ℝ) (a : Fin 48) :
    (∑ b : Fin 48, z a * (if a = b then c else 0) * z b) = c * (z a) ^ 2 := by
  have hpt : ∀ b : Fin 48,
      z a * (if a = b then c else 0) * z b = (if a = b then c * (z a * z b) else 0) := by
    intro b
    by_cases hb : a = b
    · rw [if_pos hb, if_pos hb]; ring
    · rw [if_neg hb, if_neg hb]; ring
  rw [Finset.sum_congr rfl (fun b (_ : b ∈ (Finset.univ : Finset (Fin 48))) => hpt b)]
  rw [Finset.sum_ite_eq (Finset.univ : Finset (Fin 48)) a (fun b => c * (z a * z b))]
  rw [if_pos (Finset.mem_univ a)]
  ring

/-- **The load-bearing interface.**  The whole winding-parameter dependence of the
physical quadratic form is an explicit diagonal shift plus an `(n-2)`-multiple of
the pure coupling form. -/
theorem physFormN_sub (n h : ℝ) (z : Fin 48 → ℝ) :
    KWUniform099.physFormN099 n h z - KWPhysK2096.physForm096 h z
      = ((n ^ 2 - 4) / KWPhysK2096.p096 h) * (∑ a : Fin 48, (z a) ^ 2)
        + (n - 2) * KWUniform099.qForm099 h z := by
  have hrow : ∀ a : Fin 48,
      (∑ b : Fin 48, z a * KWUniform099.KphysN099 n h a b * z b)
        = (∑ b : Fin 48, z a * KWPhysK2096.Kphys2_096 h a b * z b)
          + ((n ^ 2 - 4) / KWPhysK2096.p096 h) * (z a) ^ 2
          + (n - 2) * (∑ b : Fin 48, z a * KWUniform099.Q099 h a b * z b) := by
    intro a
    have hpt : ∀ b : Fin 48,
        z a * KWUniform099.KphysN099 n h a b * z b
          = z a * KWPhysK2096.Kphys2_096 h a b * z b
            + z a * (if a = b then (n ^ 2 - 4) / KWPhysK2096.p096 h else 0) * z b
            + (n - 2) * (z a * KWUniform099.Q099 h a b * z b) := by
      intro b
      rw [KphysN_entry n h a b]
      ring
    rw [Finset.sum_congr rfl (fun b (_ : b ∈ (Finset.univ : Finset (Fin 48))) => hpt b)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      row_diag_shift ((n ^ 2 - 4) / KWPhysK2096.p096 h) z a]
  unfold KWUniform099.physFormN099 KWPhysK2096.physForm096 KWUniform099.qForm099
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ (Finset.univ : Finset (Fin 48))) => hrow a)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ### (C3) S-to-Q row/column transport, conditional on explicit `S096` bounds -/

/-- Every `Q099` row sum of absolute values is an `S096` row sum of absolute
values; hence any uniform `S096` row bound transports verbatim. -/
theorem Q_row_abs_le {h C : ℝ}
    (hS : ∀ i : Fin 24, ∑ j : Fin 24, |KWPhysK2096.S096 h i j| ≤ C) (a : Fin 48) :
    ∑ b : Fin 48, |KWUniform099.Q099 h a b| ≤ C := by
  have hsp : ∑ b : Fin 48, |KWUniform099.Q099 h a b|
      = (∑ i : Fin 24, |KWUniform099.Q099 h a (Fin.castAdd 24 i)|)
        + ∑ i : Fin 24, |KWUniform099.Q099 h a (Fin.natAdd 24 i)| :=
    sum48_split (fun b => |KWUniform099.Q099 h a b|)
  rw [hsp]
  by_cases ha : a.val < 24
  · have h1 : ∀ i : Fin 24, |KWUniform099.Q099 h a (Fin.castAdd 24 i)| = 0 := by
      intro i
      have hb : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
      simp only [KWUniform099.Q099, if_pos ha, if_pos hb, abs_zero]
    have h2 : ∀ i : Fin 24, |KWUniform099.Q099 h a (Fin.natAdd 24 i)|
        = |KWPhysK2096.S096 h (KWPhysK2096.half096 a) i| := by
      intro i
      have hv : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
      have hb : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
      simp only [KWUniform099.Q099, if_pos ha, if_neg hb, half_natAdd, abs_neg]
    have e1 : (∑ i : Fin 24, |KWUniform099.Q099 h a (Fin.castAdd 24 i)|) = 0 :=
      Finset.sum_eq_zero (fun i _ => h1 i)
    have e2 : (∑ i : Fin 24, |KWUniform099.Q099 h a (Fin.natAdd 24 i)|)
        = ∑ i : Fin 24, |KWPhysK2096.S096 h (KWPhysK2096.half096 a) i| :=
      Finset.sum_congr rfl (fun i _ => h2 i)
    rw [e1, e2, zero_add]
    exact hS _
  · have h1 : ∀ i : Fin 24, |KWUniform099.Q099 h a (Fin.castAdd 24 i)|
        = |KWPhysK2096.S096 h (KWPhysK2096.half096 a) i| := by
      intro i
      have hb : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
      simp only [KWUniform099.Q099, if_neg ha, if_pos hb, half_castAdd]
    have h2 : ∀ i : Fin 24, |KWUniform099.Q099 h a (Fin.natAdd 24 i)| = 0 := by
      intro i
      have hv : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
      have hb : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
      simp only [KWUniform099.Q099, if_neg ha, if_neg hb, abs_zero]
    have e1 : (∑ i : Fin 24, |KWUniform099.Q099 h a (Fin.castAdd 24 i)|)
        = ∑ i : Fin 24, |KWPhysK2096.S096 h (KWPhysK2096.half096 a) i| :=
      Finset.sum_congr rfl (fun i _ => h1 i)
    have e2 : (∑ i : Fin 24, |KWUniform099.Q099 h a (Fin.natAdd 24 i)|) = 0 :=
      Finset.sum_eq_zero (fun i _ => h2 i)
    rw [e1, e2, add_zero]
    exact hS _

/-- The column analogue. -/
theorem Q_col_abs_le {h C : ℝ}
    (hS : ∀ j : Fin 24, ∑ i : Fin 24, |KWPhysK2096.S096 h i j| ≤ C) (b : Fin 48) :
    ∑ a : Fin 48, |KWUniform099.Q099 h a b| ≤ C := by
  have hsp : ∑ a : Fin 48, |KWUniform099.Q099 h a b|
      = (∑ i : Fin 24, |KWUniform099.Q099 h (Fin.castAdd 24 i) b|)
        + ∑ i : Fin 24, |KWUniform099.Q099 h (Fin.natAdd 24 i) b| :=
    sum48_split (fun a => |KWUniform099.Q099 h a b|)
  rw [hsp]
  by_cases hb : b.val < 24
  · have h1 : ∀ i : Fin 24, |KWUniform099.Q099 h (Fin.castAdd 24 i) b| = 0 := by
      intro i
      have ha : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
      simp only [KWUniform099.Q099, if_pos ha, if_pos hb, abs_zero]
    have h2 : ∀ i : Fin 24, |KWUniform099.Q099 h (Fin.natAdd 24 i) b|
        = |KWPhysK2096.S096 h i (KWPhysK2096.half096 b)| := by
      intro i
      have hv : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
      have ha : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
      simp only [KWUniform099.Q099, if_neg ha, if_pos hb, half_natAdd]
    have e1 : (∑ i : Fin 24, |KWUniform099.Q099 h (Fin.castAdd 24 i) b|) = 0 :=
      Finset.sum_eq_zero (fun i _ => h1 i)
    have e2 : (∑ i : Fin 24, |KWUniform099.Q099 h (Fin.natAdd 24 i) b|)
        = ∑ i : Fin 24, |KWPhysK2096.S096 h i (KWPhysK2096.half096 b)| :=
      Finset.sum_congr rfl (fun i _ => h2 i)
    rw [e1, e2, zero_add]
    exact hS _
  · have h1 : ∀ i : Fin 24, |KWUniform099.Q099 h (Fin.castAdd 24 i) b|
        = |KWPhysK2096.S096 h i (KWPhysK2096.half096 b)| := by
      intro i
      have ha : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
      simp only [KWUniform099.Q099, if_pos ha, if_neg hb, half_castAdd, abs_neg]
    have h2 : ∀ i : Fin 24, |KWUniform099.Q099 h (Fin.natAdd 24 i) b| = 0 := by
      intro i
      have hv : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
      have ha : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
      simp only [KWUniform099.Q099, if_neg ha, if_neg hb, abs_zero]
    have e1 : (∑ i : Fin 24, |KWUniform099.Q099 h (Fin.castAdd 24 i) b|)
        = ∑ i : Fin 24, |KWPhysK2096.S096 h i (KWPhysK2096.half096 b)| :=
      Finset.sum_congr rfl (fun i _ => h1 i)
    have e2 : (∑ i : Fin 24, |KWUniform099.Q099 h (Fin.natAdd 24 i) b|) = 0 :=
      Finset.sum_eq_zero (fun i _ => h2 i)
    rw [e1, e2, add_zero]
    exact hS _

end KWModeDiff099
