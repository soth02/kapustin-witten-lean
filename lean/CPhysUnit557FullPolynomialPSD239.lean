import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Cert557
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysUnit557FullPolynomialPSD239

lemma sum_support {n : ℕ} (e : Fin n → Fin 48)
    (he : Function.Injective e) (l : List ℕ)
    (hm : ∀ i : Fin 48, i.val ∈ l ↔ ∃ k, e k = i)
    (F : Fin 48 → ℝ) :
    (∑ i : Fin 48, if i.val ∈ l then F i else 0) = ∑ k : Fin n, F (e k) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.image e, F i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      simpa only [Finset.mem_univ, true_and] using hm i
    _ = _ := Finset.sum_image (fun a _ b _ h => he h)

lemma block_identity {n : ℕ} (e : Fin n → Fin 48)
    (he : Function.Injective e) (l : List ℕ)
    (hm : ∀ i : Fin 48, i.val ∈ l ↔ ∃ k, e k = i)
    (hi : ∀ k, l.idxOf (e k).val = k.val)
    (A : ℕ → ℕ → ℝ) (d : ℝ) (x : Fin 48 → ℝ) :
    (∑ i : Fin 48, ∑ j : Fin 48,
      (if i.val ∈ l ∧ j.val ∈ l then A (l.idxOf i.val) (l.idxOf j.val) / d else 0)
        * x i * x j) =
      (∑ k : Fin n, ∑ m : Fin n, A k.val m.val * x (e k) * x (e m)) / d := by
  classical
  have hmem (k : Fin n) : (e k).val ∈ l := (hm (e k)).2 ⟨k, rfl⟩
  calc
    _ = ∑ i : Fin 48, if i.val ∈ l then
        ∑ j : Fin 48, if j.val ∈ l then
          A (l.idxOf i.val) (l.idxOf j.val) / d * x i * x j else 0
        else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val ∈ l <;> simp [h]
    _ = ∑ k : Fin n, ∑ j : Fin 48, if j.val ∈ l then
          A (l.idxOf (e k).val) (l.idxOf j.val) / d * x (e k) * x j else 0 :=
      sum_support e he l hm _
    _ = ∑ k : Fin n, ∑ m : Fin n,
          A k.val m.val / d * x (e k) * x (e m) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sum_support e he l hm]
      simp only [hi]
    _ = _ := by
      simp only [div_mul_eq_mul_div]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]

lemma block_nonnegative {n : ℕ} (e : Fin n → Fin 48)
    (he : Function.Injective e) (l : List ℕ)
    (hm : ∀ i : Fin 48, i.val ∈ l ↔ ∃ k, e k = i)
    (hi : ∀ k, l.idxOf (e k).val = k.val)
    (A : ℕ → ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ y : Fin n → ℝ, 0 ≤ ∑ k : Fin n, ∑ m : Fin n,
        A k.val m.val * y k * y m) (x : Fin 48 → ℝ) :
    0 ≤ ∑ i : Fin 48, ∑ j : Fin 48,
      (if i.val ∈ l ∧ j.val ∈ l then A (l.idxOf i.val) (l.idxOf j.val) / d else 0)
        * x i * x j := by
  rw [block_identity e he l hm hi]
  exact div_nonneg (hp (fun k => x (e k))) hd

lemma sum_order (F : Fin 48 → Fin 48 → Fin 8 → ℝ) :
    (∑ i, ∑ j, ∑ b, F i j b) = ∑ b, ∑ i, ∑ j, F i j b := by
  calc
    _ = ∑ i, ∑ b, ∑ j, F i j b := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem literal_unit557_full_normalized_polynomial_psd
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (x : Fin (24 + 24) → ℝ) :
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
    0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
      Q i j * x i * x j := by
  classical
  dsimp only
  simp only [Finset.sum_mul]
  rw [sum_order]
  apply Finset.sum_nonneg
  intro b _
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := B557.cert557
  fin_cases b
  · exact block_nonnegative (![0, 9, 14, 16, 27, 37, 41, 42] : Fin 8 → Fin 48)
      (by decide +kernel) [0, 9, 14, 16, 27, 37, 41, 42]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g0 i j) z)
      9677875000000000 (by norm_num) (h0 z hz0 hz1) x
  · exact block_nonnegative (![1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : Fin 10 → Fin 48)
      (by decide +kernel) [1, 5, 10, 15, 20, 26, 28, 35, 36, 43]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g1 i j) z)
      9677875000000000 (by norm_num) (h1 z hz0 hz1) x
  · exact block_nonnegative (![2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : Fin 10 → Fin 48)
      (by decide +kernel) [2, 4, 11, 12, 19, 25, 29, 34, 39, 44]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g2 i j) z)
      9677875000000000 (by norm_num) (h2 z hz0 hz1) x
  · exact block_nonnegative (![3, 13, 17, 18, 24, 33, 38, 40] : Fin 8 → Fin 48)
      (by decide +kernel) [3, 13, 17, 18, 24, 33, 38, 40]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g3 i j) z)
      9677875000000000 (by norm_num) (h3 z hz0 hz1) x
  · exact block_nonnegative (![6, 45] : Fin 2 → Fin 48)
      (by decide +kernel) [6, 45]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g4 i j) z)
      557 (by norm_num) (h4 z hz0 hz1) x
  · exact block_nonnegative (![7, 23, 32, 46] : Fin 4 → Fin 48)
      (by decide +kernel) [7, 23, 32, 46]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g5 i j) z)
      557 (by norm_num) (h5 z hz0 hz1) x
  · exact block_nonnegative (![8, 22, 31, 47] : Fin 4 → Fin 48)
      (by decide +kernel) [8, 22, 31, 47]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g6 i j) z)
      557 (by norm_num) (h6 z hz0 hz1) x
  · exact block_nonnegative (![21, 30] : Fin 2 → Fin 48)
      (by decide +kernel) [21, 30]
      (by decide +kernel) (by decide +kernel)
      (fun i j => B557.pev (B557.pget B557.P_g7 i j) z)
      557 (by norm_num) (h7 z hz0 hz1) x

end CPhysUnit557FullPolynomialPSD239
