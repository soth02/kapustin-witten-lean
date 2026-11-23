/- oneshot-557 soundness of the kernel checkers in B557Fun (written once; not generated).
   pev p x evaluates an integer coefficient list at a real x. The main result interval_psd turns
   convOK (Bernstein conversion) and allPsd (Schur pivots) into nonnegativity of the quadratic
   form of the polynomial matrix on the closed interval [U/D, (U+W)/D]. -/
import B557Fun
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Finset

namespace B557

noncomputable def pev : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * pev p x

@[simp] theorem pev_nil (x : ℝ) : pev [] x = 0 := rfl
@[simp] theorem pev_cons (a : Int) (p : List Int) (x : ℝ) :
    pev (a :: p) x = (a : ℝ) + x * pev p x := rfl

theorem pev_padd : ∀ (p q : List Int) (x : ℝ), pev (padd p q) x = pev p x + pev q x
  | [], q, x => by simp [padd]
  | a :: p, [], x => by simp [padd]
  | a :: p, b :: q, x => by
    simp only [padd, pev_cons, pev_padd p q x]; push_cast; ring

theorem pev_psc (c : Int) : ∀ (p : List Int) (x : ℝ), pev (psc c p) x = (c : ℝ) * pev p x
  | [], x => by simp [psc]
  | a :: p, x => by
    simp only [psc, pev_cons, pev_psc c p x]; push_cast; ring

theorem pev_pmul : ∀ (p q : List Int) (x : ℝ), pev (pmul p q) x = pev p x * pev q x
  | [], q, x => by simp [pmul]
  | a :: p, q, x => by
    simp only [pmul, pev_padd, pev_psc, pev_cons, pev_pmul p q x]; push_cast; ring

theorem pev_psub (p q : List Int) (x : ℝ) : pev (psub p q) x = pev p x - pev q x := by
  simp only [psub, pev_padd, pev_psc]; push_cast; ring

theorem pev_allZero : ∀ (p : List Int), allZero p = true → ∀ x : ℝ, pev p x = 0
  | [], _, x => rfl
  | a :: p, h, x => by
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hp⟩ := h
    simp [ha, pev_allZero p hp x]

theorem pev_hc (r : List Int) (D : Int) (hD : (D : ℝ) ≠ 0) (x : ℝ) :
    ∀ p : List Int, pev (hc r D p) x * D = (D : ℝ) ^ p.length * pev p (pev r x / D)
  | [] => by simp [hc]
  | c :: p => by
    have ih := pev_hc r D hD x p
    simp only [hc, pev_padd, pev_pmul, pev_cons, pev_nil, List.length_cons]
    push_cast
    have e : (↑c * (D : ℝ) ^ p.length + x * 0 + pev r x * pev (hc r D p) x) * D
        = ↑c * (D : ℝ) ^ p.length * D + pev r x * (pev (hc r D p) x * D) := by ring
    rw [e, ih]
    field_simp
    ring

theorem om_facts : om 0 = [1] ∧ ∀ m, m < 48 → om (m+1) = pmul [1, -1] (om m) := by
  have h := omOK_true
  simp only [omOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun m hm => h.2 m hm⟩

theorem pev_om : ∀ m : Nat, m ≤ 48 → ∀ s : ℝ, pev (om m) s = (1 - s) ^ m
  | 0, _, s => by rw [om_facts.1]; simp
  | m+1, hm, s => by
    rw [om_facts.2 m (by omega), pev_pmul, pev_om m (by omega) s]
    simp only [pev_cons, pev_nil]; push_cast; ring

/-- bsem [b_0..b_n] s = sum_k b_k s^k (1-s)^(n-k). -/
noncomputable def bsem : List Int → ℝ → ℝ
  | [], _ => 0
  | b :: bs, s => (b : ℝ) * (1 - s) ^ bs.length + s * bsem bs s

theorem pev_bf (s : ℝ) : ∀ bs : List Int, bs.length ≤ 49 → pev (bf bs) s = bsem bs s
  | [], _ => by simp [bf, bsem]
  | b :: bs, h => by
    simp only [List.length_cons] at h
    simp only [bf, bsem, pev_padd, pev_psc, pev_cons, pev_om bs.length (by omega) s,
      pev_bf s bs (by omega)]
    push_cast; ring

theorem colOf_cons (M : List (List Nat)) (B : Raw3) (i j : Nat) :
    colOf (M :: B) i j = zget M i j :: colOf B i j := rfl

theorem colOf_length (B : Raw3) (i j : Nat) : (colOf B i j).length = B.length := by
  simp [colOf]

theorem conv_sound (n : Nat) (P : Raw3) (U W D : Int) (B : Raw3)
    (h : convOK n P U W D B = true) (hD : (D : ℝ) ≠ 0) (i j : Nat) (hi : i < n) (hj : j < n)
    (s : ℝ) : bsem (colOf B i j) s = (D : ℝ) ^ 48 * pev (pget P i j) ((U + W * s) / D) := by
  simp only [convOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hB, h2⟩ := h
  obtain ⟨hlen, hz⟩ := h2 i hi j hj
  have e1 := pev_allZero _ hz s
  rw [pev_psub, sub_eq_zero] at e1
  have e2 := pev_hc [U, W] D hD s (pget P i j)
  rw [e1, pev_bf s _ (by rw [colOf_length, hB]), hlen] at e2
  have e3 : pev [U, W] s = (U : ℝ) + W * s := by simp only [pev_cons, pev_nil]; ring
  rw [e3] at e2
  have e4 : bsem (colOf B i j) s = (D : ℝ) ^ 49 * pev (pget P i j) ((U + W * s) / D) / D := by
    rw [← e2]; field_simp
  rw [e4, pow_succ]
  field_simp
  ring

/-- Quadratic form of an integer matrix stored as nested lists. -/
noncomputable def qf (n : Nat) (M : List (List Int)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (mget M i j : ℝ) * x i * x j

theorem mget_schur (m : Nat) (M : List (List Int)) (i j : Nat) (hi : i < m) (hj : j < m) :
    mget (schur m M) i j =
      mget M 0 0 * mget M (i+1) (j+1) - mget M (i+1) 0 * mget M 0 (j+1) := by
  simp [schur, mget, List.getD_eq_getElem?_getD, List.getElem?_range, hi, hj]

theorem psd_sound : ∀ (n : Nat) (M : List (List Int)), psdOK n M = true →
    ∀ x : Fin n → ℝ, 0 ≤ qf n M x
  | 0, M, _, x => by simp [qf]
  | m+1, M, h, x => by
    simp only [psdOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨ha, hsym⟩, hrec⟩ := h
    have ih := psd_sound m (schur m M) hrec (fun i => x i.succ)
    have ha' : (0 : ℝ) < (mget M 0 0 : ℝ) := by exact_mod_cast ha
    have hS1 : ∑ j : Fin m, (mget M 0 (↑j + 1) : ℝ) * x 0 * x j.succ
        = x 0 * ∑ j : Fin m, (mget M 0 (↑j + 1) : ℝ) * x j.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    have hS2 : ∑ i : Fin m, (mget M (↑i + 1) 0 : ℝ) * x i.succ * x 0
        = x 0 * ∑ j : Fin m, (mget M 0 (↑j + 1) : ℝ) * x j.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hsym i i.isLt]; ring)
    have h3 : ∑ i : Fin m, ∑ j : Fin m, (mget (schur m M) ↑i ↑j : ℝ) * x i.succ * x j.succ
        = (mget M 0 0 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
            (mget M (↑i + 1) (↑j + 1) : ℝ) * x i.succ * x j.succ)
          - (∑ j : Fin m, (mget M 0 (↑j + 1) : ℝ) * x j.succ) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mget_schur m M i j i.isLt j.isLt, hsym i i.isLt]
      push_cast; ring
    have key : (mget M 0 0 : ℝ) * qf (m+1) M x
        = ((mget M 0 0 : ℝ) * x 0 + ∑ j : Fin m, (mget M 0 (↑j + 1) : ℝ) * x j.succ) ^ 2
          + qf m (schur m M) (fun i => x i.succ) := by
      simp only [qf, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.sum_add_distrib,
        hS1, hS2]
      rw [h3]; ring
    have hpos : 0 ≤ (mget M 0 0 : ℝ) * qf (m+1) M x := by rw [key]; positivity
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg ha' hneg
    linarith

theorem mget_dec (n : Nat) (M : List (List Nat)) (i j : Nat) (hi : i < n) (hj : j < n) :
    mget (dec n M) i j = zget M i j := by
  simp [dec, mget, List.getD_eq_getElem?_getD, List.getElem?_range, hi, hj]

noncomputable def qz (n : Nat) (M : List (List Nat)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (zget M i j : ℝ) * x i * x j

theorem qz_nonneg (n : Nat) (B : Raw3) (h : allPsd n B = true) (M : List (List Nat))
    (hM : M ∈ B) (x : Fin n → ℝ) : 0 ≤ qz n M x := by
  have hM' := List.all_eq_true.mp h M hM
  have := psd_sound n (dec n M) hM' x
  have e : qf n (dec n M) x = qz n M x := by
    unfold qf qz
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mget_dec n M i j i.isLt j.isLt]
  rw [← e]; exact this

/-- bsemM B s x = sum_k s^k (1-s)^(len-1-k) * (x^T B_k x). -/
noncomputable def bsemM (n : Nat) : Raw3 → ℝ → (Fin n → ℝ) → ℝ
  | [], _, _ => 0
  | M :: B, s, x => qz n M x * (1 - s) ^ B.length + s * bsemM n B s x

theorem sum_bsem (n : Nat) (s : ℝ) (x : Fin n → ℝ) : ∀ B : Raw3,
    ∑ i : Fin n, ∑ j : Fin n, bsem (colOf B i j) s * x i * x j = bsemM n B s x
  | [] => by simp [colOf, bsem, bsemM]
  | M :: B => by
    have ih := sum_bsem n s x B
    calc ∑ i : Fin n, ∑ j : Fin n, bsem (colOf (M :: B) i j) s * x i * x j
        = ∑ i : Fin n, ∑ j : Fin n, ((1 - s) ^ B.length * ((zget M i j : ℝ) * x i * x j)
            + s * (bsem (colOf B i j) s * x i * x j)) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          simp only [colOf_cons, bsem, colOf_length]; ring
      _ = (1 - s) ^ B.length * qz n M x
            + s * ∑ i : Fin n, ∑ j : Fin n, bsem (colOf B i j) s * x i * x j := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, qz]
      _ = bsemM n (M :: B) s x := by rw [ih]; simp only [bsemM]; ring

theorem bsemM_nonneg (n : Nat) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : Fin n → ℝ) :
    ∀ B : Raw3, (∀ M ∈ B, 0 ≤ qz n M x) → 0 ≤ bsemM n B s x
  | [], _ => by simp [bsemM]
  | M :: B, h => by
    simp only [bsemM]
    have h1 := h M (by simp)
    have h2 := bsemM_nonneg n s hs0 hs1 x B (fun M' hM' => h M' (by simp [hM']))
    have h3 : 0 ≤ (1 - s) ^ B.length := pow_nonneg (by linarith) _
    exact add_nonneg (mul_nonneg h1 h3) (mul_nonneg hs0 h2)

/-- Main soundness theorem: on [U/D, (U+W)/D] the polynomial matrix P has a nonnegative
    quadratic form, given the two kernel checks. -/
theorem interval_psd (n : Nat) (P B : Raw3) (U W D : Int) (hD : 0 < D) (hW : 0 < W)
    (hc : convOK n P U W D B = true) (hp : allPsd n B = true)
    (t : ℝ) (ht0 : (U : ℝ) / D ≤ t) (ht1 : t ≤ ((U : ℝ) + W) / D) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, pev (pget P i j) t * x i * x j := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have ht0' : (U : ℝ) ≤ D * t := by
    have := (div_le_iff₀ hDr).mp ht0; linarith
  have ht1' : D * t ≤ (U : ℝ) + W := by
    have := (le_div_iff₀ hDr).mp ht1; linarith
  set s : ℝ := (D * t - U) / W with hs
  have ht : t = (U + W * s) / D := by
    rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hWr.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hWr]; linarith
  have key : (D : ℝ) ^ 48 * ∑ i : Fin n, ∑ j : Fin n, pev (pget P i j) t * x i * x j
      = bsemM n B s x := by
    rw [← sum_bsem n s x B, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [conv_sound n P U W D B hc (ne_of_gt hDr) i j i.isLt j.isLt s, ← ht]
    ring
  have hnn : 0 ≤ bsemM n B s x :=
    bsemM_nonneg n s hs0 hs1 x B (fun M hM => qz_nonneg n B hp M hM x)
  have hpow : (0 : ℝ) < (D : ℝ) ^ 48 := pow_pos hDr 48
  rw [← key] at hnn
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hnn) hpow

end B557
