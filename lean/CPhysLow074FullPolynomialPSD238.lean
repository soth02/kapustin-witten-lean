import Mathlib.Data.Matrix.Basic
import Cert074
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysLow074FullPolynomialPSD238

/-- Reindex a sum over `Fin N` restricted to the coordinates of a list `L` by the
positions of `L`.  `hidx` (position of the `k`-th entry is `k`) encodes that `L` has
distinct entries; surjectivity is `List.getElem_of_mem`. -/
theorem reindex1 {N : ℕ} (L : List ℕ) (hlt : ∀ k : Fin L.length, L[k.val] < N)
    (hidx : ∀ k : Fin L.length, L.idxOf L[k.val] = k.val)
    (g : Fin N → ℝ) :
    ∑ i : Fin N, (if i.val ∈ L then g i else 0)
      = ∑ k : Fin L.length, g ⟨L[k.val], hlt k⟩ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => (⟨L[k.val], hlt k⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact List.getElem_mem _
  · intro a _ b _ h
    have h' : L[a.val] = L[b.val] := congrArg Fin.val h
    apply Fin.ext
    rw [← hidx a, ← hidx b, h']
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hi
    exact ⟨⟨k, hk⟩, Finset.mem_univ _, Fin.ext e⟩
  · intro k _
    rfl

/-- The full ordered quadratic form of one embedded block equals the block's own
quadratic form evaluated at the restricted vector `k ↦ x (L[k])`. -/
theorem block_form {N : ℕ} (L : List ℕ) (hlt : ∀ k : Fin L.length, L[k.val] < N)
    (hidx : ∀ k : Fin L.length, L.idxOf L[k.val] = k.val)
    (c : ℕ → ℕ → ℝ) (x : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N,
        (if i.val ∈ L ∧ j.val ∈ L then c (L.idxOf i.val) (L.idxOf j.val) else 0) * x i * x j
      = ∑ k : Fin L.length, ∑ l : Fin L.length,
          c k l * x ⟨L[k.val], hlt k⟩ * x ⟨L[l.val], hlt l⟩ := by
  have step : ∀ i : Fin N,
      ∑ j : Fin N,
          (if i.val ∈ L ∧ j.val ∈ L then c (L.idxOf i.val) (L.idxOf j.val) else 0) * x i * x j
        = if i.val ∈ L then
            ∑ j : Fin N, (if j.val ∈ L then c (L.idxOf i.val) (L.idxOf j.val) * x i * x j else 0)
          else 0 := by
    intro i
    by_cases hi : i.val ∈ L
    · rw [if_pos hi]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j.val ∈ L
      · rw [if_pos ⟨hi, hj⟩, if_pos hj]
      · rw [if_neg (fun h => hj h.2), if_neg hj]
        ring
    · rw [if_neg hi]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg (fun h => hi h.1)]
      ring
  rw [Finset.sum_congr rfl (fun i _ => step i)]
  rw [reindex1 L hlt hidx]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [reindex1 L hlt hidx]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  dsimp only
  rw [hidx k, hidx l]

/-- One embedded block is nonnegative once its own certificate is. -/
theorem block_nonneg {N : ℕ} (L : List ℕ) (hlt : ∀ k : Fin L.length, L[k.val] < N)
    (hidx : ∀ k : Fin L.length, L.idxOf L[k.val] = k.val)
    (P : B557.Raw3) (z : ℝ)
    (hP : ∀ y : Fin L.length → ℝ,
      0 ≤ ∑ k : Fin L.length, ∑ l : Fin L.length, B557.pev (B557.pget P k l) z * y k * y l)
    (x : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        (if i.val ∈ L ∧ j.val ∈ L then
          B557.pev (B557.pget P (L.idxOf i.val) (L.idxOf j.val)) z else 0) * x i * x j := by
  rw [block_form L hlt hidx (fun a b => B557.pev (B557.pget P a b) z) x]
  exact hP (fun k => x ⟨L[k.val], hlt k⟩)

/-- Interchange the block sum with the two coordinate sums. -/
theorem split_blocks {N : ℕ} (F : Fin 8 → Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (∑ b : Fin 8, F b i j) * x i * x j
      = ∑ b : Fin 8, ∑ i : Fin N, ∑ j : Fin N, F b i j * x i * x j := by
  simp only [Finset.sum_mul]
  exact (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans Finset.sum_comm

/-- The eight frozen coordinate lists of the statement. -/
def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

/-- The frozen block tables for `m = 2`. -/
noncomputable def tab2 : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]

/-- The frozen block tables for `m = 3`. -/
noncomputable def tab3 : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]

theorem idxL_lt : ∀ b : Fin 8, ∀ k : Fin (idxL b).length, (idxL b)[k.val] < 24 + 24 := by
  decide

theorem idxL_idx : ∀ b : Fin 8, ∀ k : Fin (idxL b).length, (idxL b).idxOf (idxL b)[k.val] = k.val := by
  decide

/-- Full48 assembly for any block table whose eight blocks have nonnegative forms. -/
theorem assemble (tab : Fin 8 → B557.Raw3) (z : ℝ)
    (hP : ∀ b : Fin 8, ∀ y : Fin (idxL b).length → ℝ,
      0 ≤ ∑ k : Fin (idxL b).length, ∑ l : Fin (idxL b).length,
        B557.pev (B557.pget (tab b) k l) z * y k * y l)
    (x : Fin (24 + 24) → ℝ) :
    0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
      (∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
        B557.pev (B557.pget (tab b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
      else 0) * x i * x j := by
  rw [split_blocks]
  exact Finset.sum_nonneg (fun b _ =>
    block_nonneg (idxL b) (idxL_lt b) (idxL_idx b) (tab b) z (hP b) x)

theorem hP2 (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ b : Fin 8, ∀ y : Fin (idxL b).length → ℝ,
      0 ≤ ∑ k : Fin (idxL b).length, ∑ l : Fin (idxL b).length,
        B557.pev (B557.pget (tab2 b) k l) z * y k * y l := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := B074.cert074n2
  intro b
  match b with
  | ⟨0, _⟩ => exact h0 z hz0 hz1
  | ⟨1, _⟩ => exact h1 z hz0 hz1
  | ⟨2, _⟩ => exact h2 z hz0 hz1
  | ⟨3, _⟩ => exact h3 z hz0 hz1
  | ⟨4, _⟩ => exact h4 z hz0 hz1
  | ⟨5, _⟩ => exact h5 z hz0 hz1
  | ⟨6, _⟩ => exact h6 z hz0 hz1
  | ⟨7, _⟩ => exact h7 z hz0 hz1
  | ⟨k + 8, h⟩ => exact absurd h (by omega)

theorem hP3 (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ b : Fin 8, ∀ y : Fin (idxL b).length → ℝ,
      0 ≤ ∑ k : Fin (idxL b).length, ∑ l : Fin (idxL b).length,
        B557.pev (B557.pget (tab3 b) k l) z * y k * y l := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := B074.cert074n3
  intro b
  match b with
  | ⟨0, _⟩ => exact h0 z hz0 hz1
  | ⟨1, _⟩ => exact h1 z hz0 hz1
  | ⟨2, _⟩ => exact h2 z hz0 hz1
  | ⟨3, _⟩ => exact h3 z hz0 hz1
  | ⟨4, _⟩ => exact h4 z hz0 hz1
  | ⟨5, _⟩ => exact h5 z hz0 hz1
  | ⟨6, _⟩ => exact h6 z hz0 hz1
  | ⟨7, _⟩ => exact h7 z hz0 hz1
  | ⟨k + 8, h⟩ => exact absurd h (by omega)

theorem literal_low074_full_polynomial_psd
    (m : ℤ) (hm : m = 2 ∨ m = 3)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (x : Fin (24 + 24) → ℝ) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := if m = 2 then ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7] else ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), Q i j * x i * x j := by
  intro idx tab Q
  rcases hm with rfl | rfl
  · have htab : tab = tab2 := if_pos rfl
    show 0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
      (∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
        B557.pev (B557.pget (tab b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
      else 0) * x i * x j
    rw [htab]
    exact assemble tab2 z (hP2 z hz0 hz1) x
  · have htab : tab = tab3 := if_neg (by decide)
    show 0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
      (∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
        B557.pev (B557.pget (tab b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
      else 0) * x i * x j
    rw [htab]
    exact assemble tab3 z (hP3 z hz0 hz1) x

end CPhysLow074FullPolynomialPSD238
