/-
SelectorTransport026 — job zero-all-selector-derivatives-026 (target Z0-DEC-QD-Lean).

Derivative transport for the literal 24 inverse selectors `KWBasisBridge025.selOf`
(defined over the accepted `KWBasis016.sel_*` selectors) on an arbitrary profile
`z : ℝ → Fin 24 → ℝ` whose 24 coordinates are `DifferentiableAt ℝ` at `h`, and the
full weighted derivative Gram decomposition with weights
(1,2,2; 1,2,2; 1,1,2; 1,1,2; 2,2; 2,2; 1; 1; 2; 2; 2; 2; 2; 2).

Accepted suppliers reused (read-only, never re-proved here):
 * `KWFamilyIDeriv022.deriv_lincomb`  — finite constant-linear derivative transport
   (instantiated at `Fin 1` / `Fin 2` index types, explicit differentiability).
 * `KWBasis016.norm_split_deriv`      — arbitrary-vector selector norm identity.
 * `KWBasis016.expand24`              — finite Fin 24 sum expansion.
 * `KWFamilyIDeriv022.dA0..dB2`       — the six family-I derivatives (bridged below).
No derivative formula is assumed; every transport is derived from `deriv_lincomb`
with the `hd` hypothesis.  No height restriction is needed for any statement here.
Generated from checks/gen026.py (table-driven; see that file for the selector table).
-/
import BasisBridge025
import FamilyINormalization022

set_option autoImplicit false

namespace KWSelectorTransport026

open KWBasis016 KWBasisBridge025 KWFamilyIDeriv022 KWAdmission092

/-! ## 1.  Generic transports, instantiating the accepted `deriv_lincomb`. -/

theorem d_single (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) (j : Fin 24) (c : ℝ) :
    deriv (fun t => c * z t j) h = c * deriv (fun t => z t j) h := by
  have key := deriv_lincomb z (fun _ : Fin 1 => j) (fun _ : Fin 1 => c) h (fun _ => hd j)
  simp only [Fin.sum_univ_one] at key
  exact key

theorem d_pair (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) (a b : Fin 24) (ca cb : ℝ) :
    deriv (fun t => ca * z t a + cb * z t b) h
      = ca * deriv (fun t => z t a) h + cb * deriv (fun t => z t b) h := by
  have key := deriv_lincomb z (![a, b]) (![ca, cb]) h (fun i => hd _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at key
  exact key

/-! ## 2.  The 24 literal selector transports. -/

theorem d_a0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_a0 (z t)) h = sel_a0 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_a0 (z t)) = fun t => (1 : ℝ) * z t 18 := by
    funext t; simp only [sel_a0]; ring
  rw [e, d_single z h hd 18 (1 : ℝ)]; simp only [sel_a0]; ring

theorem d_a1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_a1 (z t)) h = sel_a1 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_a1 (z t)) = fun t => (1/2 : ℝ) * z t 4 + (1/2 : ℝ) * z t 8 := by
    funext t; simp only [sel_a1]; ring
  rw [e, d_pair z h hd 4 8 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_a1]; ring

theorem d_a2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_a2 (z t)) h = sel_a2 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_a2 (z t)) = fun t => (-1/2 : ℝ) * z t 10 + (1/2 : ℝ) * z t 14 := by
    funext t; simp only [sel_a2]; ring
  rw [e, d_pair z h hd 10 14 (-1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_a2]; ring

theorem d_b0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_b0 (z t)) h = sel_b0 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_b0 (z t)) = fun t => (-1 : ℝ) * z t 15 := by
    funext t; simp only [sel_b0]; ring
  rw [e, d_single z h hd 15 (-1 : ℝ)]; simp only [sel_b0]; ring

theorem d_b1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_b1 (z t)) h = sel_b1 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_b1 (z t)) = fun t => (1/2 : ℝ) * z t 5 + (-1/2 : ℝ) * z t 7 := by
    funext t; simp only [sel_b1]; ring
  rw [e, d_pair z h hd 5 7 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_b1]; ring

theorem d_b2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_b2 (z t)) h = sel_b2 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_b2 (z t)) = fun t => (-1/2 : ℝ) * z t 11 + (-1/2 : ℝ) * z t 13 := by
    funext t; simp only [sel_b2]; ring
  rw [e, d_pair z h hd 11 13 (-1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_b2]; ring

theorem d_t0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_t0 (z t)) h = sel_t0 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_t0 (z t)) = fun t => (1 : ℝ) * z t 3 := by
    funext t; simp only [sel_t0]; ring
  rw [e, d_single z h hd 3 (1 : ℝ)]; simp only [sel_t0]; ring

theorem d_t1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_t1 (z t)) h = sel_t1 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_t1 (z t)) = fun t => (1 : ℝ) * z t 9 := by
    funext t; simp only [sel_t1]; ring
  rw [e, d_single z h hd 9 (1 : ℝ)]; simp only [sel_t1]; ring

theorem d_t2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_t2 (z t)) h = sel_t2 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_t2 (z t)) = fun t => (1/2 : ℝ) * z t 17 + (-1/2 : ℝ) * z t 19 := by
    funext t; simp only [sel_t2]; ring
  rw [e, d_pair z h hd 17 19 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_t2]; ring

theorem d_tp0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_tp0 (z t)) h = sel_tp0 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_tp0 (z t)) = fun t => (1 : ℝ) * z t 6 := by
    funext t; simp only [sel_tp0]; ring
  rw [e, d_single z h hd 6 (1 : ℝ)]; simp only [sel_tp0]; ring

theorem d_tp1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_tp1 (z t)) h = sel_tp1 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_tp1 (z t)) = fun t => (1 : ℝ) * z t 12 := by
    funext t; simp only [sel_tp1]; ring
  rw [e, d_single z h hd 12 (1 : ℝ)]; simp only [sel_tp1]; ring

theorem d_tp2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_tp2 (z t)) h = sel_tp2 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_tp2 (z t)) = fun t => (1/2 : ℝ) * z t 16 + (1/2 : ℝ) * z t 20 := by
    funext t; simp only [sel_tp2]; ring
  rw [e, d_pair z h hd 16 20 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_tp2]; ring

theorem d_u1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_u1 (z t)) h = sel_u1 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_u1 (z t)) = fun t => (1/2 : ℝ) * z t 4 + (-1/2 : ℝ) * z t 8 := by
    funext t; simp only [sel_u1]; ring
  rw [e, d_pair z h hd 4 8 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_u1]; ring

theorem d_v1 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_v1 (z t)) h = sel_v1 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_v1 (z t)) = fun t => (1/2 : ℝ) * z t 10 + (1/2 : ℝ) * z t 14 := by
    funext t; simp only [sel_v1]; ring
  rw [e, d_pair z h hd 10 14 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_v1]; ring

theorem d_u2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_u2 (z t)) h = sel_u2 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_u2 (z t)) = fun t => (1/2 : ℝ) * z t 5 + (1/2 : ℝ) * z t 7 := by
    funext t; simp only [sel_u2]; ring
  rw [e, d_pair z h hd 5 7 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_u2]; ring

theorem d_v2 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_v2 (z t)) h = sel_v2 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_v2 (z t)) = fun t => (1/2 : ℝ) * z t 11 + (-1/2 : ℝ) * z t 13 := by
    funext t; simp only [sel_v2]; ring
  rw [e, d_pair z h hd 11 13 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_v2]; ring

theorem d_s0 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_s0 (z t)) h = sel_s0 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_s0 (z t)) = fun t => (1 : ℝ) * z t 0 := by
    funext t; simp only [sel_s0]; ring
  rw [e, d_single z h hd 0 (1 : ℝ)]; simp only [sel_s0]; ring

theorem d_s21 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_s21 (z t)) h = sel_s21 (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_s21 (z t)) = fun t => (1 : ℝ) * z t 21 := by
    funext t; simp only [sel_s21]; ring
  rw [e, d_single z h hd 21 (1 : ℝ)]; simp only [sel_s21]; ring

theorem d_ap (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_ap (z t)) h = sel_ap (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_ap (z t)) = fun t => (1/2 : ℝ) * z t 1 + (1/2 : ℝ) * z t 23 := by
    funext t; simp only [sel_ap]; ring
  rw [e, d_pair z h hd 1 23 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_ap]; ring

theorem d_am (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_am (z t)) h = sel_am (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_am (z t)) = fun t => (1/2 : ℝ) * z t 1 + (-1/2 : ℝ) * z t 23 := by
    funext t; simp only [sel_am]; ring
  rw [e, d_pair z h hd 1 23 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_am]; ring

theorem d_bp (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_bp (z t)) h = sel_bp (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_bp (z t)) = fun t => (1/2 : ℝ) * z t 2 + (1/2 : ℝ) * z t 22 := by
    funext t; simp only [sel_bp]; ring
  rw [e, d_pair z h hd 2 22 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_bp]; ring

theorem d_bm (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_bm (z t)) h = sel_bm (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_bm (z t)) = fun t => (1/2 : ℝ) * z t 2 + (-1/2 : ℝ) * z t 22 := by
    funext t; simp only [sel_bm]; ring
  rw [e, d_pair z h hd 2 22 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_bm]; ring

theorem d_ga (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_ga (z t)) h = sel_ga (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_ga (z t)) = fun t => (1/2 : ℝ) * z t 17 + (1/2 : ℝ) * z t 19 := by
    funext t; simp only [sel_ga]; ring
  rw [e, d_pair z h hd 17 19 (1/2 : ℝ) (1/2 : ℝ)]; simp only [sel_ga]; ring

theorem d_de (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => sel_de (z t)) h = sel_de (fun i => deriv (fun t => z t i) h) := by
  have e : (fun t => sel_de (z t)) = fun t => (1/2 : ℝ) * z t 16 + (-1/2 : ℝ) * z t 20 := by
    funext t; simp only [sel_de]; ring
  rw [e, d_pair z h hd 16 20 (1/2 : ℝ) (-1/2 : ℝ)]; simp only [sel_de]; ring

/-! ## 3.  Weight table and literal reductions (all `rfl`). -/

noncomputable def wt026 (k : Fin 24) : ℝ :=
  match (k : ℕ) with
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 1 | 8 => 2 | 9 => 1 | 10 => 1 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 1 | 17 => 1 | 18 => 2 | 19 => 2 | 20 => 2 | 21 => 2 | 22 => 2 | 23 => 2 | _ => 0

theorem selOf_0 (z : Fin 24 → ℝ) : selOf 0 z = sel_a0 z := rfl
theorem selOf_1 (z : Fin 24 → ℝ) : selOf 1 z = sel_a1 z := rfl
theorem selOf_2 (z : Fin 24 → ℝ) : selOf 2 z = sel_a2 z := rfl
theorem selOf_3 (z : Fin 24 → ℝ) : selOf 3 z = sel_b0 z := rfl
theorem selOf_4 (z : Fin 24 → ℝ) : selOf 4 z = sel_b1 z := rfl
theorem selOf_5 (z : Fin 24 → ℝ) : selOf 5 z = sel_b2 z := rfl
theorem selOf_6 (z : Fin 24 → ℝ) : selOf 6 z = sel_t0 z := rfl
theorem selOf_7 (z : Fin 24 → ℝ) : selOf 7 z = sel_t1 z := rfl
theorem selOf_8 (z : Fin 24 → ℝ) : selOf 8 z = sel_t2 z := rfl
theorem selOf_9 (z : Fin 24 → ℝ) : selOf 9 z = sel_tp0 z := rfl
theorem selOf_10 (z : Fin 24 → ℝ) : selOf 10 z = sel_tp1 z := rfl
theorem selOf_11 (z : Fin 24 → ℝ) : selOf 11 z = sel_tp2 z := rfl
theorem selOf_12 (z : Fin 24 → ℝ) : selOf 12 z = sel_u1 z := rfl
theorem selOf_13 (z : Fin 24 → ℝ) : selOf 13 z = sel_v1 z := rfl
theorem selOf_14 (z : Fin 24 → ℝ) : selOf 14 z = sel_u2 z := rfl
theorem selOf_15 (z : Fin 24 → ℝ) : selOf 15 z = sel_v2 z := rfl
theorem selOf_16 (z : Fin 24 → ℝ) : selOf 16 z = sel_s0 z := rfl
theorem selOf_17 (z : Fin 24 → ℝ) : selOf 17 z = sel_s21 z := rfl
theorem selOf_18 (z : Fin 24 → ℝ) : selOf 18 z = sel_ap z := rfl
theorem selOf_19 (z : Fin 24 → ℝ) : selOf 19 z = sel_am z := rfl
theorem selOf_20 (z : Fin 24 → ℝ) : selOf 20 z = sel_bp z := rfl
theorem selOf_21 (z : Fin 24 → ℝ) : selOf 21 z = sel_bm z := rfl
theorem selOf_22 (z : Fin 24 → ℝ) : selOf 22 z = sel_ga z := rfl
theorem selOf_23 (z : Fin 24 → ℝ) : selOf 23 z = sel_de z := rfl

theorem wt026_0 : wt026 0 = 1 := rfl
theorem wt026_1 : wt026 1 = 2 := rfl
theorem wt026_2 : wt026 2 = 2 := rfl
theorem wt026_3 : wt026 3 = 1 := rfl
theorem wt026_4 : wt026 4 = 2 := rfl
theorem wt026_5 : wt026 5 = 2 := rfl
theorem wt026_6 : wt026 6 = 1 := rfl
theorem wt026_7 : wt026 7 = 1 := rfl
theorem wt026_8 : wt026 8 = 2 := rfl
theorem wt026_9 : wt026 9 = 1 := rfl
theorem wt026_10 : wt026 10 = 1 := rfl
theorem wt026_11 : wt026 11 = 2 := rfl
theorem wt026_12 : wt026 12 = 2 := rfl
theorem wt026_13 : wt026 13 = 2 := rfl
theorem wt026_14 : wt026 14 = 2 := rfl
theorem wt026_15 : wt026 15 = 2 := rfl
theorem wt026_16 : wt026 16 = 1 := rfl
theorem wt026_17 : wt026 17 = 1 := rfl
theorem wt026_18 : wt026 18 = 2 := rfl
theorem wt026_19 : wt026 19 = 2 := rfl
theorem wt026_20 : wt026 20 = 2 := rfl
theorem wt026_21 : wt026 21 = 2 := rfl
theorem wt026_22 : wt026 22 = 2 := rfl
theorem wt026_23 : wt026 23 = 2 := rfl

/-! ## 4.  All-selector transport. -/

theorem all_selector_derivatives026 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    ∀ k : Fin 24, deriv (fun t => selOf k (z t)) h = selOf k (fun i => deriv (fun t => z t i) h) := by
  intro k
  fin_cases k
  exacts [d_a0 z h hd, d_a1 z h hd, d_a2 z h hd, d_b0 z h hd, d_b1 z h hd, d_b2 z h hd, d_t0 z h hd, d_t1 z h hd, d_t2 z h hd, d_tp0 z h hd, d_tp1 z h hd, d_tp2 z h hd, d_u1 z h hd, d_v1 z h hd, d_u2 z h hd, d_v2 z h hd, d_s0 z h hd, d_s21 z h hd, d_ap z h hd, d_am z h hd, d_bp z h hd, d_bm z h hd, d_ga z h hd, d_de z h hd]

/-! ## 5.  Weighted derivative Gram decomposition on actual profile derivatives. -/

theorem weighted_norm026 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    (∑ i : Fin 24, (deriv (fun t => z t i) h) ^ 2)
      = ∑ k : Fin 24, wt026 k * (deriv (fun t => selOf k (z t)) h) ^ 2 := by
  have T := all_selector_derivatives026 z h hd
  simp only [T]
  rw [norm_split_deriv (fun i => deriv (fun t => z t i) h), expand24 (fun k => wt026 k * (selOf k (fun i => deriv (fun t => z t i) h)) ^ 2)]
  simp only [selOf_0, selOf_1, selOf_2, selOf_3, selOf_4, selOf_5, selOf_6, selOf_7, selOf_8, selOf_9, selOf_10, selOf_11, selOf_12, selOf_13, selOf_14, selOf_15, selOf_16, selOf_17, selOf_18, selOf_19, selOf_20, selOf_21, selOf_22, selOf_23, wt026_0, wt026_1, wt026_2, wt026_3, wt026_4, wt026_5, wt026_6, wt026_7, wt026_8, wt026_9, wt026_10, wt026_11, wt026_12, wt026_13, wt026_14, wt026_15, wt026_16, wt026_17, wt026_18, wt026_19, wt026_20, wt026_21, wt026_22, wt026_23]
  ring

theorem weighted_norm_explicit026 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    (∑ i : Fin 24, (deriv (fun t => z t i) h) ^ 2)
      = (deriv (fun t => selOf 0 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 1 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 2 (z t)) h) ^ 2 + (deriv (fun t => selOf 3 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 4 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 5 (z t)) h) ^ 2 + (deriv (fun t => selOf 6 (z t)) h) ^ 2 + (deriv (fun t => selOf 7 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 8 (z t)) h) ^ 2 + (deriv (fun t => selOf 9 (z t)) h) ^ 2 + (deriv (fun t => selOf 10 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 11 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 12 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 13 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 14 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 15 (z t)) h) ^ 2 + (deriv (fun t => selOf 16 (z t)) h) ^ 2 + (deriv (fun t => selOf 17 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 18 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 19 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 20 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 21 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 22 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 23 (z t)) h) ^ 2 := by
  rw [weighted_norm026 z h hd, expand24 (fun k => wt026 k * (deriv (fun t => selOf k (z t)) h) ^ 2)]
  simp only [wt026_0, wt026_1, wt026_2, wt026_3, wt026_4, wt026_5, wt026_6, wt026_7, wt026_8, wt026_9, wt026_10, wt026_11, wt026_12, wt026_13, wt026_14, wt026_15, wt026_16, wt026_17, wt026_18, wt026_19, wt026_20, wt026_21, wt026_22, wt026_23]
  ring

theorem pw_weighted_norm026 (z : ℝ → Fin 24 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => z t i) h) ^ 2)
      = KWFamilyI091.pw h * ∑ k : Fin 24, wt026 k * (deriv (fun t => selOf k (z t)) h) ^ 2 := by
  rw [weighted_norm026 z h hd]

/-! ## 6.  The six family-I derivatives as selector transports (k = 0..5). -/

theorem fiA0_transport026 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyA092 z t 0) h = deriv (fun t => selOf 0 (z t)) h := by
  rw [dA0 z h hd, all_selector_derivatives026 z h hd 0]; simp only [selOf_0, sel_a0]
theorem fiA1_transport026 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyA092 z t 1) h = deriv (fun t => selOf 1 (z t)) h := by
  rw [dA1 z h hd, all_selector_derivatives026 z h hd 1]; simp only [selOf_1, sel_a1]
theorem fiA2_transport026 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyA092 z t 2) h = deriv (fun t => selOf 2 (z t)) h := by
  rw [dA2 z h hd, all_selector_derivatives026 z h hd 2]; simp only [selOf_2, sel_a2]
theorem fiB0_transport026 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyB092 z t 0) h = deriv (fun t => selOf 3 (z t)) h := by
  rw [dB0 z h hd, all_selector_derivatives026 z h hd 3]; simp only [selOf_3, sel_b0]
theorem fiB1_transport026 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyB092 z t 1) h = deriv (fun t => selOf 4 (z t)) h := by
  rw [dB1 z h hd, all_selector_derivatives026 z h hd 4]; simp only [selOf_4, sel_b1]
theorem fiB2_transport026 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    deriv (fun t => familyB092 z t 2) h = deriv (fun t => selOf 5 (z t)) h := by
  rw [dB2 z h hd, all_selector_derivatives026 z h hd 5]; simp only [selOf_5, sel_b2]

end KWSelectorTransport026
