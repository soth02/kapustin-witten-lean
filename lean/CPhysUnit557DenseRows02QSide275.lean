import Cert557
import Mathlib.Data.Matrix.Basic
set_option autoImplicit false
open scoped BigOperators
namespace CPhysUnit557DenseRows02QSide275

/-- The literal S57CJ / STATEMENT.lean index groups (byte-identical list literal). -/
noncomputable def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

/-- The eight literal groups are pairwise disjoint. -/
theorem idx_disjoint : ∀ b g : Fin 8, b ≠ g → ∀ n ∈ idxL b, n ∉ idxL g := by
  unfold idxL
  decide

/-- Q-side collapse: for i, j in the same literal group g, the gated eight-term sum defining Q
reduces to the single g-th table entry divided by den g. Arbitrary tab, den, z. -/
theorem Q_collapse (z : ℝ) (i j : Fin (24 + 24)) (tab : Fin 8 → B557.Raw3) (den : Fin 8 → ℝ)
    (g : Fin 8) (hi : i.val ∈ idxL g) (hj : j.val ∈ idxL g) :
    (∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
        B557.pev (B557.pget (tab b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z / den b
      else 0)
      = B557.pev (B557.pget (tab g) ((idxL g).idxOf i.val) ((idxL g).idxOf j.val)) z / den g := by
  rw [Finset.sum_eq_single g]
  · rw [if_pos ⟨hi, hj⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hib, _⟩
    exact idx_disjoint b g hb _ hib hi
  · intro h
    exact absurd (Finset.mem_univ g) h

/-- The Q side of `literal_unit557_dense_row_02` with the statement's own literal `idx`, `tab`,
`den`, `Q` lets (copied verbatim): under the same-group antecedent, Q i j is the single table
entry of the shared group. This says nothing about `Pclear`. -/
theorem Q_side_literal (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 2 ∨ i.val = 26) :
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
    (∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g) →
      ∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g ∧
        Q i j = B557.pev (B557.pget (tab g) ((idx g).idxOf i.val) ((idx g).idxOf j.val)) z / den g := by
  intro idx tab den Q hg
  obtain ⟨g, hig, hjg⟩ := hg
  exact ⟨g, hig, hjg, Q_collapse z i j tab den g hig hjg⟩

/-- Owned-row group location: row 2 lies in group 2 at position 0, row 26 in group 1 at position 5. -/
theorem owned_rows_groups :
    (2 ∈ idxL 2 ∧ (idxL 2).idxOf 2 = 0) ∧ (26 ∈ idxL 1 ∧ (idxL 1).idxOf 26 = 5) := by
  unfold idxL
  decide

end CPhysUnit557DenseRows02QSide275
