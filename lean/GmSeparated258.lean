import GmOffDiagonalValues215
import GmParamFourier251
import GmVertical252
import GmDiagPaste255
import GmMatrixTopology257
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmSeparated258
theorem sep_piece258
    (hPlus : ∀ (i : Fin 5) (n : Fin 3 → ℤ),
      ContinuousOn (fun p : ℝ × ℝ => mult i (kPlus n p.1 p.2) n p.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hMinus : ∀ (i : Fin 5) (n : Fin 3 → ℤ),
      ContinuousOn (fun p : ℝ × ℝ => mult i (kMinus n p.1 p.2) n p.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (c h0 : ℝ) (hc : 0 < c) (hc2 : c < 2) (hh : 0 < h0) (i : Fin 5) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × (Fin 3 → ℝ) =>
        F216 (fun n : Fin 3 → ℤ =>
          mult i (if q.1.2 ≤ q.1.1 then kPlus n q.1.1 q.1.2
            else kMinus n q.1.1 q.1.2) n q.1.1) q.2)
      ({p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧
          h0 ≤ |p.1 - p.2|} ×ˢ Set.univ) := by
  -- Step 1: per-mode continuity in the DEFAULT Matrix topology (before any letI).
  have hmode : ∀ n : Fin 3 → ℤ, ContinuousOn
      (fun p : ℝ × ℝ => mult i (if p.2 ≤ p.1 then kPlus n p.1 p.2
        else kMinus n p.1 p.2) n p.1)
      {p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧
          h0 ≤ |p.1 - p.2|} := by
    intro n
    have hpos : ∀ p ∈ ({p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧
        h0 ≤ |p.1 - p.2|} : Set (ℝ × ℝ)), p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
      fun p hp => ⟨lt_of_lt_of_le hc hp.1, lt_of_lt_of_le hc hp.2.2.1⟩
    have hpaste := GmDiagPaste255.paste_diag255
      {p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧ h0 ≤ |p.1 - p.2|}
      (fun p : ℝ × ℝ => mult i (kPlus n p.1 p.2) n p.1)
      (fun p : ℝ × ℝ => mult i (kMinus n p.1 p.2) n p.1)
      ((hPlus i n).mono (fun p hp => hpos p hp.1))
      ((hMinus i n).mono (fun p hp => hpos p hp.1))
      (fun p hp he => by
        exfalso
        have h1 : |p.1 - p.2| = 0 := by rw [he, sub_self, abs_zero]
        have h2 : h0 ≤ |p.1 - p.2| := hp.2.2.2.2
        linarith)
    refine hpaste.congr ?_
    intro p _
    exact apply_ite (fun K : M24 => mult i K n p.1) (p.2 ≤ p.1) _ _
  -- Step 2: the 1419 linfty majorant, made summable by U252V(b).
  obtain ⟨D, κ, _hD, hκ, hB⟩ :=
    GmOffDiagonalValues215.all_lattice_offdiag_rows215 c h0 hc hc2 hh
  have hu : Summable (fun n : Fin 3 → ℤ => D * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|)) :=
    (GmVertical252.exp_weight_summable252 κ hκ).mul_left D
  -- Step 3: the linfty normed structure, inside the proof only.
  letI : NormedAddCommGroup M24 := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℂ M24 := Matrix.linftyOpNormedSpace
  haveI : CompleteSpace M24 := FiniteDimensional.complete ℂ M24
  -- Step 4: coefficientwise continuity and the bound in the linfty structure.
  have hc' := fun n : Fin 3 → ℤ =>
    GmMatrixTopology257.continuousOn_linfty_of_matrix257 _ _ (hmode n)
  -- Step 5: the M-test of 1604 at E := M24.
  have h := GmParamFourier251.continuousOn_F216_param251 (E := M24)
    {p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧ h0 ≤ |p.1 - p.2|}
    (fun (p : ℝ × ℝ) (n : Fin 3 → ℤ) =>
      mult i (if p.2 ≤ p.1 then kPlus n p.1 p.2 else kMinus n p.1 p.2) n p.1)
    (fun n : Fin 3 → ℤ => D * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|))
    hc' hu
    (fun p hp n => (hB i p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 n).2.1)
  -- Step 6: transfer back to the default instances of the stated goal.
  exact GmMatrixTopology257.continuousOn_matrix_of_linfty257 _ _ h
end GmSeparated258
