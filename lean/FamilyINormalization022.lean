/-
Job `zero-familyi-derivative-interface-022`, target `Z0-DEC-R-FI-Lean`, part 2.

THE TWO COMPLETE FAMILY-I `E` NORMALIZATION INTERFACES.

For an arbitrary real 24-profile `z : ℝ → Fin 24 → ℝ`, an arbitrary height
`0 < h < 1` and EXPLICIT coordinate differentiability `∀ i, DifferentiableAt ℝ
(fun t => z t i) h`, each of `FI-A` and `FI-B` gets all four clauses:

 1. selector round trips (selector-after-embedding is the identity on arbitrary
    real triples; embedding-after-selector is the literal five-slot BLOCK
    projection, which is proved NOT to be all of `z`);
 2. the derivative of each literal selected profile is the selector applied to
    the coordinate derivatives (the halves and signs are carried through);
 3. the Euclidean squared derivative of the block projection is the Gram-weighted
    `dy0^2 + 2*dy1^2 + 2*dy2^2`;
 4. the FULL correspondence
      `pw h * Σ_i (d/dt P z t i)^2 + B012 h (P z h) (P z h) = KWFamilyI091.E (sel z) h`.

The accepted nine-entry matrix matches `fia_full_match` / `fib_full_match` are
consumed exactly at their accepted types; no matrix entry is recomputed.
Clause 4 is an identity for ONE family-I block, not for the entire 24-coordinate
raw energy.  No sign, positivity, integrability or endpoint claim is made.
-/
import SelectorDerivative022

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFamilyIDeriv022

open KWZeroRaw012 KWPhysK2096 KWRawRestrictions020 KWRestrictions021 KWFamilyIB021 KWAdmission092

/-! ## 1.  The two literal block projections. -/

/-- Family-A block projection `PA z t = embed colA (familyA092 z t)`. -/
noncomputable def PA (z : ℝ → Fin 24 → ℝ) (t : ℝ) : Fin 24 → ℝ := embed colA (familyA092 z t)
/-- Family-B block projection. -/
noncomputable def PB (z : ℝ → Fin 24 → ℝ) (t : ℝ) : Fin 24 → ℝ := embed colB (familyB092 z t)

/-! ## 2.  Embedding values at the literal block slots. -/

theorem embA_18 (y : Fin 3 → ℝ) : embed colA y 18 = y 0 := by
  rw [embed_eq, n18, colA0, colA1, colA2, cA0_at, cA1_at, cA2_at]
  simp (config := { decide := true }) [eval_all, jj18, ii4, ii8, ii10, ii14] <;> norm_num
theorem embA_4 (y : Fin 3 → ℝ) : embed colA y 4 = y 1 := by
  rw [embed_eq, n4, colA0, colA1, colA2, cA0_at, cA1_at, cA2_at]
  simp (config := { decide := true }) [eval_all, jj18, ii4, ii8, ii10, ii14] <;> norm_num
theorem embA_8 (y : Fin 3 → ℝ) : embed colA y 8 = y 1 := by
  rw [embed_eq, n8, colA0, colA1, colA2, cA0_at, cA1_at, cA2_at]
  simp (config := { decide := true }) [eval_all, jj18, ii4, ii8, ii10, ii14] <;> norm_num
theorem embA_10 (y : Fin 3 → ℝ) : embed colA y 10 = -y 2 := by
  rw [embed_eq, n10, colA0, colA1, colA2, cA0_at, cA1_at, cA2_at]
  simp (config := { decide := true }) [eval_all, jj18, ii4, ii8, ii10, ii14] <;> norm_num
theorem embA_14 (y : Fin 3 → ℝ) : embed colA y 14 = y 2 := by
  rw [embed_eq, n14, colA0, colA1, colA2, cA0_at, cA1_at, cA2_at]
  simp (config := { decide := true }) [eval_all, jj18, ii4, ii8, ii10, ii14] <;> norm_num

theorem embB_15 (y : Fin 3 → ℝ) : embed colB y 15 = -y 0 := by
  rw [embed_eq, n15, colB0, colB1, colB2, cB0_at, cB1_at, cB2_at]
  simp (config := { decide := true }) [eval_all, jj15, ii5, ii7, ii11, ii13] <;> norm_num
theorem embB_5 (y : Fin 3 → ℝ) : embed colB y 5 = y 1 := by
  rw [embed_eq, n5, colB0, colB1, colB2, cB0_at, cB1_at, cB2_at]
  simp (config := { decide := true }) [eval_all, jj15, ii5, ii7, ii11, ii13] <;> norm_num
theorem embB_7 (y : Fin 3 → ℝ) : embed colB y 7 = -y 1 := by
  rw [embed_eq, n7, colB0, colB1, colB2, cB0_at, cB1_at, cB2_at]
  simp (config := { decide := true }) [eval_all, jj15, ii5, ii7, ii11, ii13] <;> norm_num
theorem embB_11 (y : Fin 3 → ℝ) : embed colB y 11 = -y 2 := by
  rw [embed_eq, n11, colB0, colB1, colB2, cB0_at, cB1_at, cB2_at]
  simp (config := { decide := true }) [eval_all, jj15, ii5, ii7, ii11, ii13] <;> norm_num
theorem embB_13 (y : Fin 3 → ℝ) : embed colB y 13 = -y 2 := by
  rw [embed_eq, n13, colB0, colB1, colB2, cB0_at, cB1_at, cB2_at]
  simp (config := { decide := true }) [eval_all, jj15, ii5, ii7, ii11, ii13] <;> norm_num

/-! ## 3.  Clause 1: the selector round trips. -/

/-- Selector after embedding is the identity on ARBITRARY real triples.  This is
where the frozen halves are exactly right: each doubled column contributes twice,
so the half restores `y`. -/
theorem selA_embed (y : Fin 3 → ℝ) (t : ℝ) : familyA092 (fun _ => embed colA y) t = y := by
  funext k
  fin_cases k
  · show embed colA y 18 = y 0
    exact embA_18 y
  · show (embed colA y 4 + embed colA y 8) / 2 = y 1
    rw [embA_4, embA_8]; ring
  · show (-embed colA y 10 + embed colA y 14) / 2 = y 2
    rw [embA_10, embA_14]; ring

theorem selB_embed (y : Fin 3 → ℝ) (t : ℝ) : familyB092 (fun _ => embed colB y) t = y := by
  funext k
  fin_cases k
  · show -embed colB y 15 = y 0
    rw [embB_15]; ring
  · show (embed colB y 5 - embed colB y 7) / 2 = y 1
    rw [embB_5, embB_7]; ring
  · show (-embed colB y 11 - embed colB y 13) / 2 = y 2
    rw [embB_11, embB_13]; ring

/-- Embedding after selector is the literal block projection (definitional). -/
theorem embedA_sel (z : ℝ → Fin 24 → ℝ) (t : ℝ) : embed colA (familyA092 z t) = PA z t := rfl
theorem embedB_sel (z : ℝ → Fin 24 → ℝ) (t : ℝ) : embed colB (familyB092 z t) = PB z t := rfl

/-- The block projection VANISHES outside the five family-A slots: it is a block,
not all of `z`. -/
theorem PA_off (z : ℝ → Fin 24 → ℝ) (t : ℝ) (i : Fin 24) (h18 : i ≠ jj18) (h4 : i ≠ ii4)
    (h8 : i ≠ ii8) (h10 : i ≠ ii10) (h14 : i ≠ ii14) : PA z t i = 0 := by
  rw [PA, embed_eq, colA0, colA1, colA2, cA0_at, cA1_at, cA2_at,
    e012_ne h18, e012_ne h4, e012_ne h8, e012_ne h10, e012_ne h14]
  ring

theorem PB_off (z : ℝ → Fin 24 → ℝ) (t : ℝ) (i : Fin 24) (h15 : i ≠ jj15) (h5 : i ≠ ii5)
    (h7 : i ≠ ii7) (h11 : i ≠ ii11) (h13 : i ≠ ii13) : PB z t i = 0 := by
  rw [PB, embed_eq, colB0, colB1, colB2, cB0_at, cB1_at, cB2_at,
    e012_ne h15, e012_ne h5, e012_ne h7, e012_ne h11, e012_ne h13]
  ring

/-- Explicit witness that the block projection is NOT the identity on `z`. -/
theorem PA_not_identity : ∃ (z : ℝ → Fin 24 → ℝ) (t : ℝ), PA z t ≠ z t := by
  refine ⟨fun _ _ => 1, 0, ?_⟩
  intro hc
  have hz : PA (fun _ _ => (1 : ℝ)) 0 (0 : Fin 24) = 0 :=
    PA_off _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hc] at hz
  norm_num at hz

theorem PB_not_identity : ∃ (z : ℝ → Fin 24 → ℝ) (t : ℝ), PB z t ≠ z t := by
  refine ⟨fun _ _ => 1, 0, ?_⟩
  intro hc
  have hz : PB (fun _ _ => (1 : ℝ)) 0 (0 : Fin 24) = 0 :=
    PB_off _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hc] at hz
  norm_num at hz

/-! ## 4.  Clause 2: derivative transport, specialized from `deriv_lincomb`. -/

theorem dA0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyA092 z t 0) h = deriv (fun t => z t 18) h := by
  have e : (fun t => familyA092 z t 0)
      = (fun t => ∑ a : Fin 2, (![(1 : ℝ), 0] a) * z t (![(18 : Fin 24), 18] a)) := by
    funext t
    rw [familyA092_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [e, deriv_lincomb z (![(18 : Fin 24), 18]) (![(1 : ℝ), 0]) h (fun a => hd _)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dA1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyA092 z t 1) h
      = (deriv (fun t => z t 4) h + deriv (fun t => z t 8) h) / 2 := by
  have e : (fun t => familyA092 z t 1)
      = (fun t => ∑ a : Fin 2, (![(1 : ℝ) / 2, 1 / 2] a) * z t (![(4 : Fin 24), 8] a)) := by
    funext t
    rw [familyA092_one]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [e, deriv_lincomb z (![(4 : Fin 24), 8]) (![(1 : ℝ) / 2, 1 / 2]) h (fun a => hd _)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dA2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyA092 z t 2) h
      = (-deriv (fun t => z t 10) h + deriv (fun t => z t 14) h) / 2 := by
  have e : (fun t => familyA092 z t 2)
      = (fun t => ∑ a : Fin 2, (![-((1 : ℝ) / 2), 1 / 2] a) * z t (![(10 : Fin 24), 14] a)) := by
    funext t
    rw [familyA092_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [e, deriv_lincomb z (![(10 : Fin 24), 14]) (![-((1 : ℝ) / 2), 1 / 2]) h (fun a => hd _)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dB0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyB092 z t 0) h = -deriv (fun t => z t 15) h := by
  have e : (fun t => familyB092 z t 0)
      = (fun t => ∑ a : Fin 2, (![(-1 : ℝ), 0] a) * z t (![(15 : Fin 24), 15] a)) := by
    funext t
    rw [familyB092_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [e, deriv_lincomb z (![(15 : Fin 24), 15]) (![(-1 : ℝ), 0]) h (fun a => hd _)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dB1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyB092 z t 1) h
      = (deriv (fun t => z t 5) h - deriv (fun t => z t 7) h) / 2 := by
  have e : (fun t => familyB092 z t 1)
      = (fun t => ∑ a : Fin 2, (![(1 : ℝ) / 2, -((1 : ℝ) / 2)] a) * z t (![(5 : Fin 24), 7] a)) := by
    funext t
    rw [familyB092_one]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [e, deriv_lincomb z (![(5 : Fin 24), 7]) (![(1 : ℝ) / 2, -((1 : ℝ) / 2)]) h (fun a => hd _)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dB2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyB092 z t 2) h
      = (-deriv (fun t => z t 11) h - deriv (fun t => z t 13) h) / 2 := by
  have e : (fun t => familyB092 z t 2)
      = (fun t => ∑ a : Fin 2,
          (![-((1 : ℝ) / 2), -((1 : ℝ) / 2)] a) * z t (![(11 : Fin 24), 13] a)) := by
    funext t
    rw [familyB092_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [e, deriv_lincomb z (![(11 : Fin 24), 13]) (![-((1 : ℝ) / 2), -((1 : ℝ) / 2)]) h
      (fun a => hd _)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-! ## 5.  Differentiability of the selected profiles. -/

theorem diffA (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    ∀ k : Fin 3, DifferentiableAt ℝ (fun t => familyA092 z t k) h := by
  intro k
  fin_cases k
  · exact hd 18
  · exact ((hd 4).add (hd 8)).div_const 2
  · exact (((hd 10).neg).add (hd 14)).div_const 2

theorem diffB (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    ∀ k : Fin 3, DifferentiableAt ℝ (fun t => familyB092 z t k) h := by
  intro k
  fin_cases k
  · exact (hd 15).neg
  · exact ((hd 5).sub (hd 7)).div_const 2
  · exact (((hd 11).neg).sub (hd 13)).div_const 2

/-! ## 6.  Coordinate derivatives of the block projections. -/

theorem derivPA (z : ℝ → Fin 24 → ℝ) (h : ℝ) (i : Fin 24)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => PA z t i) h
      = KWFamilyI091.dy (familyA092 z) 0 h * cA0 i
        + KWFamilyI091.dy (familyA092 z) 1 h * cA1 i
        + KWFamilyI091.dy (familyA092 z) 2 h * cA2 i := by
  have e : (fun t => PA z t i)
      = (fun t => ∑ k : Fin 3, (colA k i) * familyA092 z t ((fun k : Fin 3 => k) k)) := by
    funext t
    simp only [PA, embed, Fin.sum_univ_three]
    ring
  rw [e, deriv_lincomb (fun t => familyA092 z t) (fun k : Fin 3 => k) (fun k => colA k i) h
      (fun k => diffA z h hd k)]
  simp only [Fin.sum_univ_three, colA0, colA1, colA2, KWFamilyI091.dy]
  ring

theorem derivPB (z : ℝ → Fin 24 → ℝ) (h : ℝ) (i : Fin 24)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => PB z t i) h
      = KWFamilyI091.dy (familyB092 z) 0 h * cB0 i
        + KWFamilyI091.dy (familyB092 z) 1 h * cB1 i
        + KWFamilyI091.dy (familyB092 z) 2 h * cB2 i := by
  have e : (fun t => PB z t i)
      = (fun t => ∑ k : Fin 3, (colB k i) * familyB092 z t ((fun k : Fin 3 => k) k)) := by
    funext t
    simp only [PB, embed, Fin.sum_univ_three]
    ring
  rw [e, deriv_lincomb (fun t => familyB092 z t) (fun k : Fin 3 => k) (fun k => colB k i) h
      (fun k => diffB z h hd k)]
  simp only [Fin.sum_univ_three, colB0, colB1, colB2, KWFamilyI091.dy]
  ring

/-! ## 7.  Clause 3: the Gram-weighted squared derivative, weights `(1,2,2)`. -/

theorem gradA (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    (∑ i : Fin 24, (deriv (fun t => PA z t i) h) ^ 2)
      = (KWFamilyI091.dy (familyA092 z) 0 h) ^ 2
        + 2 * (KWFamilyI091.dy (familyA092 z) 1 h) ^ 2
        + 2 * (KWFamilyI091.dy (familyA092 z) 2 h) ^ 2 := by
  have hstep : ∀ i : Fin 24, (deriv (fun t => PA z t i) h) ^ 2
      = (KWFamilyI091.dy (familyA092 z) 0 h * cA0 i
          + KWFamilyI091.dy (familyA092 z) 1 h * cA1 i
          + KWFamilyI091.dy (familyA092 z) 2 h * cA2 i) ^ 2 := by
    intro i; rw [derivPA z h i hd]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), gram_expand3 cA0 cA1 cA2,
    gram_A00, gram_A11, gram_A22, gram_A01, gram_A02, gram_A12]
  ring

theorem gradB (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    (∑ i : Fin 24, (deriv (fun t => PB z t i) h) ^ 2)
      = (KWFamilyI091.dy (familyB092 z) 0 h) ^ 2
        + 2 * (KWFamilyI091.dy (familyB092 z) 1 h) ^ 2
        + 2 * (KWFamilyI091.dy (familyB092 z) 2 h) ^ 2 := by
  have hstep : ∀ i : Fin 24, (deriv (fun t => PB z t i) h) ^ 2
      = (KWFamilyI091.dy (familyB092 z) 0 h * cB0 i
          + KWFamilyI091.dy (familyB092 z) 1 h * cB1 i
          + KWFamilyI091.dy (familyB092 z) 2 h * cB2 i) ^ 2 := by
    intro i; rw [derivPB z h i hd]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), gram_expand3 cB0 cB1 cB2,
    gram_B00, gram_B11, gram_B22, gram_B01, gram_B02, gram_B12]
  ring

/-! ## 8.  The raw potential on the block, via the ACCEPTED nine-entry matches. -/

theorem potA (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (PA z h) (PA z h)
      = KWFamilyI091.M00 h * (familyA092 z h 0) ^ 2
        + KWFamilyI091.M11 h * (familyA092 z h 1) ^ 2
        + KWFamilyI091.M22 h * (familyA092 z h 2) ^ 2
        + 2 * KWFamilyI091.M01 h * (familyA092 z h 0) * (familyA092 z h 1)
        + 2 * KWFamilyI091.M02 h * (familyA092 z h 0) * (familyA092 z h 2)
        + 2 * KWFamilyI091.M12 h * (familyA092 z h 1) * (familyA092 z h 2) := by
  have hP : PA z h = (fun i => familyA092 z h 0 * cA0 i + familyA092 z h 1 * cA1 i
      + familyA092 z h 2 * cA2 i) := by
    funext i; rw [PA, embed_eq, colA0, colA1, colA2]
  obtain ⟨m00, m01, m10, m11, m02, m20, m12, m21, m22⟩ := fia_full_match h h0 h1
  rw [hP, B012_bilin3, m00, m01, m10, m11, m02, m20, m12, m21, m22]
  ring

theorem potB (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (PB z h) (PB z h)
      = KWFamilyI091.M00 h * (familyB092 z h 0) ^ 2
        + KWFamilyI091.M11 h * (familyB092 z h 1) ^ 2
        + KWFamilyI091.M22 h * (familyB092 z h 2) ^ 2
        + 2 * KWFamilyI091.M01 h * (familyB092 z h 0) * (familyB092 z h 1)
        + 2 * KWFamilyI091.M02 h * (familyB092 z h 0) * (familyB092 z h 2)
        + 2 * KWFamilyI091.M12 h * (familyB092 z h 1) * (familyB092 z h 2) := by
  have hP : PB z h = (fun i => familyB092 z h 0 * cB0 i + familyB092 z h 1 * cB1 i
      + familyB092 z h 2 * cB2 i) := by
    funext i; rw [PB, embed_eq, colB0, colB1, colB2]
  obtain ⟨m00, m01, m10, m11, m02, m20, m12, m21, m22⟩ := fib_full_match h h0 h1
  rw [hP, B012_bilin3, m00, m01, m10, m11, m02, m20, m12, m21, m22]
  ring

/-! ## 9.  Clause 4: the FULL original-coordinate correspondence. -/

/-- **FI-A complete `E` normalization.**  Weighted squared derivative of the
literal block projection in ORIGINAL coordinates plus the accepted raw potential
on that block equals the literal family-I energy of the literal selector. -/
theorem fullA (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => PA z t i) h) ^ 2)
      + B012 h (PA z h) (PA z h) = KWFamilyI091.E (familyA092 z) h := by
  rw [gradA z h hd, potA z h h0 h1, KWFamilyI091.E]
  ring

/-- **FI-B complete `E` normalization.** -/
theorem fullB (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => PB z t i) h) ^ 2)
      + B012 h (PB z h) (PB z h) = KWFamilyI091.E (familyB092 z) h := by
  rw [gradB z h hd, potB z h h0 h1, KWFamilyI091.E]
  ring

/-! ## 10.  The exported AND package: BOTH complete normalization interfaces. -/

/-- **Both complete family-I normalization interfaces**, all four clauses each. -/
theorem familyI_normalization022 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    ((∀ (y : Fin 3 → ℝ) (t : ℝ), familyA092 (fun _ => embed colA y) t = y)
        ∧ (∀ t : ℝ, embed colA (familyA092 z t) = PA z t)
        ∧ (∃ (w : ℝ → Fin 24 → ℝ) (t : ℝ), PA w t ≠ w t))
      ∧ (deriv (fun t => familyA092 z t 0) h = deriv (fun t => z t 18) h
        ∧ deriv (fun t => familyA092 z t 1) h
            = (deriv (fun t => z t 4) h + deriv (fun t => z t 8) h) / 2
        ∧ deriv (fun t => familyA092 z t 2) h
            = (-deriv (fun t => z t 10) h + deriv (fun t => z t 14) h) / 2)
      ∧ ((∑ i : Fin 24, (deriv (fun t => PA z t i) h) ^ 2)
          = (KWFamilyI091.dy (familyA092 z) 0 h) ^ 2
            + 2 * (KWFamilyI091.dy (familyA092 z) 1 h) ^ 2
            + 2 * (KWFamilyI091.dy (familyA092 z) 2 h) ^ 2)
      ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => PA z t i) h) ^ 2)
          + B012 h (PA z h) (PA z h) = KWFamilyI091.E (familyA092 z) h)
      ∧ ((∀ (y : Fin 3 → ℝ) (t : ℝ), familyB092 (fun _ => embed colB y) t = y)
        ∧ (∀ t : ℝ, embed colB (familyB092 z t) = PB z t)
        ∧ (∃ (w : ℝ → Fin 24 → ℝ) (t : ℝ), PB w t ≠ w t))
      ∧ (deriv (fun t => familyB092 z t 0) h = -deriv (fun t => z t 15) h
        ∧ deriv (fun t => familyB092 z t 1) h
            = (deriv (fun t => z t 5) h - deriv (fun t => z t 7) h) / 2
        ∧ deriv (fun t => familyB092 z t 2) h
            = (-deriv (fun t => z t 11) h - deriv (fun t => z t 13) h) / 2)
      ∧ ((∑ i : Fin 24, (deriv (fun t => PB z t i) h) ^ 2)
          = (KWFamilyI091.dy (familyB092 z) 0 h) ^ 2
            + 2 * (KWFamilyI091.dy (familyB092 z) 1 h) ^ 2
            + 2 * (KWFamilyI091.dy (familyB092 z) 2 h) ^ 2)
      ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => PB z t i) h) ^ 2)
          + B012 h (PB z h) (PB z h) = KWFamilyI091.E (familyB092 z) h) :=
  ⟨⟨selA_embed, embedA_sel z, PA_not_identity⟩,
    ⟨dA0 z h hd, dA1 z h hd, dA2 z h hd⟩,
    gradA z h hd,
    fullA z h h0 h1 hd,
    ⟨selB_embed, embedB_sel z, PB_not_identity⟩,
    ⟨dB0 z h hd, dB1 z h hd, dB2 z h hd⟩,
    gradB z h hd,
    fullB z h h0 h1 hd⟩

end KWFamilyIDeriv022
