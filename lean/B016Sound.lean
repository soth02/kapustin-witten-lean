/- oneshot-016 soundness of the degree-parametrised conversion check convN (B016Fun), on top of
   the oneshot-557 soundness lemmas (B557Sound: pev_hc, pev_bf, pev_allZero, sum_bsem,
   bsemM_nonneg, qz_nonneg). interval_psdN is B557.interval_psd with the degree 48 replaced by
   any N <= 48 (the (1-s)^m table om is kernel-checked for m <= 48); unit_psdN is the case [0,1]. -/
import B016Fun
import B557Sound

set_option autoImplicit false
open Finset

namespace B016
open B557

theorem conv_soundN (N n : Nat) (hN : N ≤ 48) (P : Raw3) (U W D : Int) (B : Raw3)
    (h : convN N n P U W D B = true) (hD : (D : ℝ) ≠ 0) (i j : Nat) (hi : i < n) (hj : j < n)
    (s : ℝ) : bsem (colOf B i j) s = (D : ℝ) ^ N * pev (pget P i j) ((U + W * s) / D) := by
  simp only [convN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hB, h2⟩ := h
  obtain ⟨hlen, hz⟩ := h2 i hi j hj
  have e1 := pev_allZero _ hz s
  rw [pev_psub, sub_eq_zero] at e1
  have e2 := pev_hc [U, W] D hD s (pget P i j)
  have hlb : (colOf B i j).length ≤ 49 := by rw [colOf_length, hB]; omega
  rw [e1, pev_bf s _ hlb, hlen] at e2
  have e3 : pev [U, W] s = (U : ℝ) + W * s := by simp only [pev_cons, pev_nil]; ring
  rw [e3] at e2
  have e4 : bsem (colOf B i j) s = (D : ℝ) ^ (N + 1) * pev (pget P i j) ((U + W * s) / D) / D := by
    rw [← e2]; field_simp
  rw [e4, pow_succ]
  field_simp
  ring

/-- Main soundness theorem, degree N <= 48: on [U/D, (U+W)/D] the polynomial matrix P has a
    nonnegative quadratic form, given the two kernel checks. -/
theorem interval_psdN (N n : Nat) (hN : N ≤ 48) (P B : Raw3) (U W D : Int) (hD : 0 < D)
    (hW : 0 < W) (hc : convN N n P U W D B = true) (hp : allPsd n B = true)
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
  have key : (D : ℝ) ^ N * ∑ i : Fin n, ∑ j : Fin n, pev (pget P i j) t * x i * x j
      = bsemM n B s x := by
    rw [← sum_bsem n s x B, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [conv_soundN N n hN P U W D B hc (ne_of_gt hDr) i j i.isLt j.isLt s, ← ht]
    ring
  have hnn : 0 ≤ bsemM n B s x :=
    bsemM_nonneg n s hs0 hs1 x B (fun M hM => qz_nonneg n B hp M hM x)
  have hpow : (0 : ℝ) < (D : ℝ) ^ N := pow_pos hDr N
  rw [← key] at hnn
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hnn) hpow

/-- The whole interval [0,1] (U = 0, W = 1, D = 1). -/
theorem unit_psdN (N n : Nat) (hN : N ≤ 48) (P B : Raw3)
    (hc : convN N n P 0 1 1 B = true) (hp : allPsd n B = true) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, pev (pget P i j) t * x i * x j := by
  intro t h0 h1 x
  exact interval_psdN N n hN P B 0 1 1 (by norm_num) (by norm_num) hc hp t
    (by push_cast; linarith) (by push_cast; linarith) x

end B016
