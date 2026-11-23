import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import Cert557
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557Rows04_05Clearing272Entry

/-! Exterior-zero probe for entry (4,24) of the row-04 target, with the raw
correction table `raw` an arbitrary parameter (the guard of `Cj` reads only `idx`).
Ported base lemmas: `j_row_zero`, `L_row_zero`, `G_row_zero`, `L_col_zero` from the
accepted S16RB00_01 source (Row00) and `entries_G_4`, `entries_G_5` from the accepted
S16RB04_05 source, verbatim up to namespace. -/

abbrev IDX : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

theorem sep_4_24 : ∀ b : Fin 8, ¬ (4 ∈ IDX b ∧ 24 ∈ IDX b) := by decide
theorem sep_29_24 : ∀ b : Fin 8, ¬ (29 ∈ IDX b ∧ 24 ∈ IDX b) := by decide
theorem sep_mid : ∀ l : Fin 48,
    (∀ b : Fin 8, ¬ (4 ∈ IDX b ∧ l.val ∈ IDX b)) ∨ (∀ b : Fin 8, ¬ (l.val ∈ IDX b ∧ 24 ∈ IDX b)) := by
  decide

theorem sep_5_24 : ∀ b : Fin 8, ¬ (5 ∈ IDX b ∧ 24 ∈ IDX b) := by decide
theorem sep_28_24 : ∀ b : Fin 8, ¬ (28 ∈ IDX b ∧ 24 ∈ IDX b) := by decide
theorem sep_mid5 : ∀ l : Fin 48,
    (∀ b : Fin 8, ¬ (5 ∈ IDX b ∧ l.val ∈ IDX b)) ∨ (∀ b : Fin 8, ¬ (l.val ∈ IDX b ∧ 24 ∈ IDX b)) := by
  decide

section Ported
open KWCPhysFrame007
theorem j_row_zero (k : Fin 8) : KWCPhys363.j 0 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem L_row_zero (k : Fin 24) : L 0 k = 0 := by
  fin_cases k <;> norm_num [L, kr, slot, fibre, adT]
theorem G_row_zero (k : Fin 24) : G 0 k = 0 := by
  simp [G, kr, slot, fibre, j_row_zero, L_row_zero]
theorem G_col_zero (k : Fin 24) : G k 0 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 0) k
  simpa [Matrix.transpose_apply, G_row_zero] using ht
theorem L_col_zero (k : Fin 24) : L k 0 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 0) k
  simpa [Matrix.transpose_apply, L_row_zero] using ht

theorem entries_G_4 (j : Fin 24) : G 4 j = if j.val = 5 then -1 else 0 := by
  fin_cases j
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (1 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * -1 = -1
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num


theorem entries_G_5 (j : Fin 24) : G 5 j = if j.val = 4 then 1 else 0 := by
  fin_cases j
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * 1 = 1
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (1 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num


end Ported

/-- Rows indexed by `S` of `A` are supported inside `S`. -/
def Inv (S : Fin (24 + 24) → Prop) (A : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) : Prop :=
  ∀ r k, S r → ¬ S k → A r k = 0

theorem inv_add {S : Fin (24 + 24) → Prop} {A B : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ}
    (hA : Inv S A) (hB : Inv S B) : Inv S (A + B) := by
  intro r k hr hk; rw [Matrix.add_apply, hA r k hr hk, hB r k hr hk, add_zero]
theorem inv_sub {S : Fin (24 + 24) → Prop} {A B : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ}
    (hA : Inv S A) (hB : Inv S B) : Inv S (A - B) := by
  intro r k hr hk; rw [Matrix.sub_apply, hA r k hr hk, hB r k hr hk, sub_zero]
theorem inv_smul {S : Fin (24 + 24) → Prop} {A : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ}
    (c : ℝ) (hA : Inv S A) : Inv S (c • A) := by
  intro r k hr hk; rw [Matrix.smul_apply, hA r k hr hk, smul_zero]
theorem inv_one {S : Fin (24 + 24) → Prop} : Inv S (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) := by
  intro r k hr hk
  exact Matrix.one_apply_ne (fun h => hk (h ▸ hr))
theorem inv_mul {S : Fin (24 + 24) → Prop} {A B : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ}
    (hA : Inv S A) (hB : Inv S B) : Inv S (A * B) := by
  intro r k hr hk
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : S l
  · rw [hB l k hl hk, mul_zero]
  · rw [hA r l hr hl, zero_mul]

theorem inv_Lambda {S : Fin (24 + 24) → Prop} (hM : Inv S CPhysUnitLambda145.ModeM) :
    Inv S (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) := by
  unfold CPhysUnitLambda145.Lambda CPhysUnitLambda145.Pi
  exact inv_add hM (inv_smul _ (inv_smul _ (inv_mul (inv_mul (inv_mul hM (inv_sub hM inv_one))
    (inv_sub hM (inv_smul _ inv_one))) (inv_sub hM (inv_smul _ inv_one)))))

theorem M_cc (r c : Fin 24) :
    CPhysUnitLambda145.ModeM (Fin.castAdd 24 r) (Fin.castAdd 24 c) = if r = c then 1 else 0 := by
  simp only [CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right]
theorem M_cn (r c : Fin 24) :
    CPhysUnitLambda145.ModeM (Fin.castAdd 24 r) (Fin.natAdd 24 c) = G r c := by
  simp only [CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right]
theorem M_nc (r c : Fin 24) :
    CPhysUnitLambda145.ModeM (Fin.natAdd 24 r) (Fin.castAdd 24 c) = -G r c := by
  simp only [CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right]
theorem M_nn (r c : Fin 24) :
    CPhysUnitLambda145.ModeM (Fin.natAdd 24 r) (Fin.natAdd 24 c) = if r = c then 1 else 0 := by
  simp only [CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right]

/-- Rows 4 and 29 (= Re 4, Im 5) of `ModeM` stay inside `{4, 29}`. -/
theorem inv_M_4_29 : Inv (fun r => r = 4 ∨ r = 29) CPhysUnitLambda145.ModeM := by
  intro r k hr hk
  have e4 : (4 : Fin (24 + 24)) = Fin.castAdd 24 (4 : Fin 24) := by decide
  have e29 : (29 : Fin (24 + 24)) = Fin.natAdd 24 (5 : Fin 24) := by decide
  revert hk
  refine Fin.addCases (fun c => ?_) (fun c => ?_) k <;> intro hk <;>
    rcases hr with rfl | rfl
  · rw [e4, M_cc, if_neg]
    intro hc; apply hk; left; rw [e4, ← hc]
  · rw [e29, M_nc, entries_G_5, if_neg, neg_zero]
    intro hc; apply hk; left; exact Fin.ext (by simp [hc] <;> rfl)
  · rw [e4, M_cn, entries_G_4, if_neg]
    intro hc; apply hk; right; exact Fin.ext (by simp [hc] <;> rfl)
  · rw [e29, M_nn, if_neg]
    intro hc; apply hk; right; rw [e29, ← hc]

/-- Row 24 (= Im 0) of `ModeM` is the unit row. -/
theorem inv_M_24 : Inv (fun r => r = 24) CPhysUnitLambda145.ModeM := by
  intro r k hr hk
  have e24 : (24 : Fin (24 + 24)) = Fin.natAdd 24 (0 : Fin 24) := by decide
  subst hr
  revert hk
  refine Fin.addCases (fun c => ?_) (fun c => ?_) k <;> intro hk
  · rw [e24, M_nc, G_row_zero, neg_zero]
  · rw [e24, M_nn, if_neg]
    intro hc; apply hk; rw [e24, ← hc]

/-- Rows 5 and 28 (= Re 5, Im 4) of `ModeM` stay inside `{5, 28}`. -/
theorem inv_M_5_28 : Inv (fun r => r = 5 ∨ r = 28) CPhysUnitLambda145.ModeM := by
  intro r k hr hk
  have e5 : (5 : Fin (24 + 24)) = Fin.castAdd 24 (5 : Fin 24) := by decide
  have e28 : (28 : Fin (24 + 24)) = Fin.natAdd 24 (4 : Fin 24) := by decide
  revert hk
  refine Fin.addCases (fun c => ?_) (fun c => ?_) k <;> intro hk <;>
    rcases hr with rfl | rfl
  · rw [e5, M_cc, if_neg]
    intro hc; apply hk; left; rw [e5, ← hc]
  · rw [e28, M_nc, entries_G_4, if_neg, neg_zero]
    intro hc; apply hk; left; exact Fin.ext (by simp [hc] <;> rfl)
  · rw [e5, M_cn, entries_G_5, if_neg]
    intro hc; apply hk; right; exact Fin.ext (by simp [hc] <;> rfl)
  · rw [e28, M_nn, if_neg]
    intro hc; apply hk; right; rw [e28, ← hc]

theorem exterior_04_24 (raw : Fin 8 → List (List (List ℚ)))
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 :=
      ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
        B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7];
    let den : Fin 8 → ℝ :=
      ![9677875000000000, 9677875000000000, 9677875000000000,
        9677875000000000, 557, 557, 557, 557];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b)
          ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z / den b
      else 0;
    Q 4 24 = (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 *
      (1 + z ^ 2) ^ 18) * H (2 * z / (1 + z ^ 2)) 4 24 := by
  intro idx0 Cj α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H idx tab den Q
  have hCj : ∀ (m : Fin 8) (a c : Fin (24 + 24)),
      (∀ b : Fin 8, ¬ (a.val ∈ idx0 b ∧ c.val ∈ idx0 b)) → Cj m a c = 0 := by
    intro m a c hb
    exact Finset.sum_eq_zero (fun b _ => if_neg (hb b))
  have hCorr : ∀ (t : ℝ) (a c : Fin (24 + 24)),
      (∀ b : Fin 8, ¬ (a.val ∈ idx0 b ∧ c.val ∈ idx0 b)) → Corr t a c = 0 := by
    intro t a c hb
    show (∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j) a c = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero (fun m _ => by rw [Matrix.smul_apply, hCj m a c hb, smul_zero])
  have hCorrp : ∀ (t : ℝ) (a c : Fin (24 + 24)),
      (∀ b : Fin 8, ¬ (a.val ∈ idx0 b ∧ c.val ∈ idx0 b)) → Corrp t a c = 0 := by
    intro t a c hb
    show (∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j) a c = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero (fun m _ => by rw [Matrix.smul_apply, hCj m a c hb, smul_zero])
  have s424 : ∀ b : Fin 8, ¬ ((4 : Fin (24 + 24)).val ∈ idx0 b ∧ (24 : Fin (24 + 24)).val ∈ idx0 b) :=
    sep_4_24
  have s2924 : ∀ b : Fin 8, ¬ ((29 : Fin (24 + 24)).val ∈ idx0 b ∧ (24 : Fin (24 + 24)).val ∈ idx0 b) :=
    sep_29_24
  have smid : ∀ l : Fin (24 + 24),
      (∀ b : Fin 8, ¬ ((4 : Fin (24 + 24)).val ∈ idx0 b ∧ l.val ∈ idx0 b)) ∨
        (∀ b : Fin 8, ¬ (l.val ∈ idx0 b ∧ (24 : Fin (24 + 24)).val ∈ idx0 b)) := sep_mid
  have hΛ4 : ∀ l : Fin (24 + 24), ¬ (l = 4 ∨ l = 29) → Λ 4 l = 0 :=
    fun l hl => inv_Lambda inv_M_4_29 4 l (Or.inl rfl) hl
  have hΛ24 : ∀ l : Fin (24 + 24), l ≠ 24 → Λ l 24 = 0 := by
    intro l hl
    have hs := CPhysUnitLambda145.Lambda_symmetric
    have := inv_Lambda inv_M_24 24 l rfl hl
    rw [← hs, Matrix.transpose_apply] at this
    exact this
  have hMM : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 4 24 = 0 :=
    inv_mul inv_M_4_29 inv_M_4_29 4 24 (Or.inl rfl) (by decide)
  have hΛ424 : Λ 4 24 = 0 := hΛ4 24 (by decide)
  have h1 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 4 24 = 0 :=
    Matrix.one_apply_ne (by decide)
  have hr : ∀ A : Matrix (Fin 24) (Fin 24) ℂ, rho A 4 24 = -(A 4 0).im := fun A => rfl
  have hlift : ∀ X : Mat24, (CPhysOutputHermitianSymmetries134.lift X 4 0).im = 0 := by
    intro X; simp [CPhysOutputHermitianSymmetries134.lift]
  have hP1 : ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) 4 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun k _ => by simp [CPhysOutputHermitianSymmetries134.lift, L_col_zero])
  have hP2 : (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 4 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun k _ => by simp [CPhysOutputHermitianSymmetries134.lift, L_col_zero])
  have hHz : ∀ h : ℝ, 0 < h → h < 1 → H h 4 24 = 0 := by
    intro h hh0 hh1
    have hF : H h =
        (h ^ 2 * (q h) ^ 2)⁻¹ •
            rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) +
          α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
            (2 : ℝ) • Λ + 1) +
          ((α / 4 - δ) / h ^ 2) • 1 +
          rho ((4 * Complex.I / (q h : ℂ)) •
            ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) -
            (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
              (CPhysOutputHermitianSymmetries134.lift L *
                CPhysOutputHermitianSymmetries134.lift L)) +
          (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
          (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
          (h ^ 2 * p h / α) • (Corr h * Corr h) :=
      CPhysUnit557RawResidualExpansion240.literal_raw_unit557_residual_expansion Cj h hh0 hh1
    have hC : Corr h 4 24 = 0 := hCorr h 4 24 s424
    have hCp : Corrp h 4 24 = 0 := hCorrp h 4 24 s424
    have hΛC : (Λ * Corr h) 4 24 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hl : l = 4 ∨ l = 29
      · rcases hl with rfl | rfl
        · rw [hCorr h _ _ s424, mul_zero]
        · rw [hCorr h _ _ s2924, mul_zero]
      · rw [hΛ4 l hl, zero_mul]
    have hCΛ : (Corr h * Λ) 4 24 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hl : l = 24
      · subst hl; rw [hC, zero_mul]
      · rw [hΛ24 l hl, mul_zero]
    have hCC : (Corr h * Corr h) 4 24 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      rcases smid l with hb | hb
      · rw [hCorr h _ _ hb, zero_mul]
      · rw [hCorr h _ _ hb, mul_zero]
    rw [hF]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hr, hlift,
      hP1, hP2, hMM, hΛ424, h1, hC, hCp, hΛC, hCΛ, hCC]
    simp
  have hd : 0 < 1 + z ^ 2 := by positivity
  have hh0 : 0 < 2 * z / (1 + z ^ 2) := div_pos (by positivity) hd
  have hh1 : 2 * z / (1 + z ^ 2) < 1 := by
    rw [div_lt_one hd]; nlinarith [sq_nonneg (z - 1)]
  have hQ : Q 4 24 = 0 := Finset.sum_eq_zero (fun b _ => if_neg (s424 b))
  rw [hQ, hHz _ hh0 hh1, mul_zero]

theorem exterior_05_24 (raw : Fin 8 → List (List (List ℚ)))
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 :=
      ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
        B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7];
    let den : Fin 8 → ℝ :=
      ![9677875000000000, 9677875000000000, 9677875000000000,
        9677875000000000, 557, 557, 557, 557];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b)
          ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z / den b
      else 0;
    Q 5 24 = (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 *
      (1 + z ^ 2) ^ 18) * H (2 * z / (1 + z ^ 2)) 5 24 := by
  intro idx0 Cj α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H idx tab den Q
  have hCj : ∀ (m : Fin 8) (a c : Fin (24 + 24)),
      (∀ b : Fin 8, ¬ (a.val ∈ idx0 b ∧ c.val ∈ idx0 b)) → Cj m a c = 0 := by
    intro m a c hb
    exact Finset.sum_eq_zero (fun b _ => if_neg (hb b))
  have hCorr : ∀ (t : ℝ) (a c : Fin (24 + 24)),
      (∀ b : Fin 8, ¬ (a.val ∈ idx0 b ∧ c.val ∈ idx0 b)) → Corr t a c = 0 := by
    intro t a c hb
    show (∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j) a c = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero (fun m _ => by rw [Matrix.smul_apply, hCj m a c hb, smul_zero])
  have hCorrp : ∀ (t : ℝ) (a c : Fin (24 + 24)),
      (∀ b : Fin 8, ¬ (a.val ∈ idx0 b ∧ c.val ∈ idx0 b)) → Corrp t a c = 0 := by
    intro t a c hb
    show (∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j) a c = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero (fun m _ => by rw [Matrix.smul_apply, hCj m a c hb, smul_zero])
  have s524 : ∀ b : Fin 8, ¬ ((5 : Fin (24 + 24)).val ∈ idx0 b ∧ (24 : Fin (24 + 24)).val ∈ idx0 b) :=
    sep_5_24
  have s2824 : ∀ b : Fin 8, ¬ ((28 : Fin (24 + 24)).val ∈ idx0 b ∧ (24 : Fin (24 + 24)).val ∈ idx0 b) :=
    sep_28_24
  have smid : ∀ l : Fin (24 + 24),
      (∀ b : Fin 8, ¬ ((5 : Fin (24 + 24)).val ∈ idx0 b ∧ l.val ∈ idx0 b)) ∨
        (∀ b : Fin 8, ¬ (l.val ∈ idx0 b ∧ (24 : Fin (24 + 24)).val ∈ idx0 b)) := sep_mid5
  have hΛ5 : ∀ l : Fin (24 + 24), ¬ (l = 5 ∨ l = 28) → Λ 5 l = 0 :=
    fun l hl => inv_Lambda inv_M_5_28 5 l (Or.inl rfl) hl
  have hΛ24 : ∀ l : Fin (24 + 24), l ≠ 24 → Λ l 24 = 0 := by
    intro l hl
    have hs := CPhysUnitLambda145.Lambda_symmetric
    have := inv_Lambda inv_M_24 24 l rfl hl
    rw [← hs, Matrix.transpose_apply] at this
    exact this
  have hMM : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 5 24 = 0 :=
    inv_mul inv_M_5_28 inv_M_5_28 5 24 (Or.inl rfl) (by decide)
  have hΛ524 : Λ 5 24 = 0 := hΛ5 24 (by decide)
  have h1 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 5 24 = 0 :=
    Matrix.one_apply_ne (by decide)
  have hr : ∀ A : Matrix (Fin 24) (Fin 24) ℂ, rho A 5 24 = -(A 5 0).im := fun A => rfl
  have hlift : ∀ X : Mat24, (CPhysOutputHermitianSymmetries134.lift X 5 0).im = 0 := by
    intro X; simp [CPhysOutputHermitianSymmetries134.lift]
  have hP1 : ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) 5 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun k _ => by simp [CPhysOutputHermitianSymmetries134.lift, L_col_zero])
  have hP2 : (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 5 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun k _ => by simp [CPhysOutputHermitianSymmetries134.lift, L_col_zero])
  have hHz : ∀ h : ℝ, 0 < h → h < 1 → H h 5 24 = 0 := by
    intro h hh0 hh1
    have hF : H h =
        (h ^ 2 * (q h) ^ 2)⁻¹ •
            rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) +
          α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
            (2 : ℝ) • Λ + 1) +
          ((α / 4 - δ) / h ^ 2) • 1 +
          rho ((4 * Complex.I / (q h : ℂ)) •
            ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) -
            (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
              (CPhysOutputHermitianSymmetries134.lift L *
                CPhysOutputHermitianSymmetries134.lift L)) +
          (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
          (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
          (h ^ 2 * p h / α) • (Corr h * Corr h) :=
      CPhysUnit557RawResidualExpansion240.literal_raw_unit557_residual_expansion Cj h hh0 hh1
    have hC : Corr h 5 24 = 0 := hCorr h 5 24 s524
    have hCp : Corrp h 5 24 = 0 := hCorrp h 5 24 s524
    have hΛC : (Λ * Corr h) 5 24 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hl : l = 5 ∨ l = 28
      · rcases hl with rfl | rfl
        · rw [hCorr h _ _ s524, mul_zero]
        · rw [hCorr h _ _ s2824, mul_zero]
      · rw [hΛ5 l hl, zero_mul]
    have hCΛ : (Corr h * Λ) 5 24 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hl : l = 24
      · subst hl; rw [hC, zero_mul]
      · rw [hΛ24 l hl, mul_zero]
    have hCC : (Corr h * Corr h) 5 24 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      rcases smid l with hb | hb
      · rw [hCorr h _ _ hb, zero_mul]
      · rw [hCorr h _ _ hb, mul_zero]
    rw [hF]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hr, hlift,
      hP1, hP2, hMM, hΛ524, h1, hC, hCp, hΛC, hCΛ, hCC]
    simp
  have hd : 0 < 1 + z ^ 2 := by positivity
  have hh0 : 0 < 2 * z / (1 + z ^ 2) := div_pos (by positivity) hd
  have hh1 : 2 * z / (1 + z ^ 2) < 1 := by
    rw [div_lt_one hd]; nlinarith [sq_nonneg (z - 1)]
  have hQ : Q 5 24 = 0 := Finset.sum_eq_zero (fun b _ => if_neg (s524 b))
  rw [hQ, hHz _ hh0 hh1, mul_zero]

end CPhysUnit557Rows04_05Clearing272Entry
