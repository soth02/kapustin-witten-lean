/- oneshot-074 soundness of the B074Fun checkers (written once; not generated). Reuses the lemmas of
   B557Sound (oneshot-557, imported read-only): pev ring-hom lemmas, pev_hc, pev_bf, psd_sound/qz_nonneg,
   sum_bsem and bsemM_nonneg. The main result interval_psdN is interval_psd with the degree 48 replaced
   by any N <= 48 and with exact zero coefficient matrices accepted. -/
import B074Fun
import B557Sound

set_option autoImplicit false
open Finset

namespace B074
open B557

theorem convN_sound (N n : Nat) (hN : N ≤ 48) (P : Raw3) (U W D : Int) (B : Raw3)
    (h : convN N n P U W D B = true) (hD : (D : ℝ) ≠ 0) (i j : Nat) (hi : i < n) (hj : j < n)
    (s : ℝ) : bsem (colOf B i j) s = (D : ℝ) ^ N * pev (pget P i j) ((U + W * s) / D) := by
  simp only [convN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hB, h2⟩ := h
  obtain ⟨hlen, hz⟩ := h2 i hi j hj
  have e1 := pev_allZero _ hz s
  rw [pev_psub, sub_eq_zero] at e1
  have e2 := pev_hc [U, W] D hD s (pget P i j)
  rw [e1, pev_bf s _ (by rw [colOf_length, hB]; omega), hlen] at e2
  have e3 : pev [U, W] s = (U : ℝ) + W * s := by simp only [pev_cons, pev_nil]; ring
  rw [e3] at e2
  have e5 : bsem (colOf B i j) s * D
      = (D : ℝ) ^ N * pev (pget P i j) ((U + W * s) / D) * D := by
    rw [e2]; ring
  exact mul_right_cancel₀ hD e5

theorem qz_zero (n : Nat) (M : List (List Nat)) (h : zeroOK n M = true) (x : Fin n → ℝ) :
    qz n M x = 0 := by
  simp only [zeroOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  unfold qz
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  rw [h i i.isLt j j.isLt]
  simp

theorem qz_nonneg0 (n : Nat) (B : Raw3) (h : allPsd0 n B = true) (M : List (List Nat))
    (hM : M ∈ B) (x : Fin n → ℝ) : 0 ≤ qz n M x := by
  have hM' := List.all_eq_true.mp h M hM
  simp only [psd0OK, Bool.or_eq_true] at hM'
  rcases hM' with hz | hp
  · rw [qz_zero n M hz x]
  · exact qz_nonneg n [M] (by simp [allPsd, hp]) M (by simp) x

/-- Main soundness theorem: on [U/D, (U+W)/D] the polynomial matrix P (degree N <= 48) has a
    nonnegative quadratic form, given the two kernel checks. -/
theorem interval_psdN (N n : Nat) (hN : N ≤ 48) (P B : Raw3) (U W D : Int) (hD : 0 < D)
    (hW : 0 < W) (hc : convN N n P U W D B = true) (hp : allPsd0 n B = true)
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
    rw [convN_sound N n hN P U W D B hc (ne_of_gt hDr) i j i.isLt j.isLt s, ← ht]
    ring
  have hnn : 0 ≤ bsemM n B s x :=
    bsemM_nonneg n s hs0 hs1 x B (fun M hM => qz_nonneg0 n B hp M hM x)
  have hpow : (0 : ℝ) < (D : ℝ) ^ N := pow_pos hDr N
  rw [← key] at hnn
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hnn) hpow

end B074
