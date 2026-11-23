import GmKernelContinuity251
import GmEqualHeight251
import GmDiagPaste255
import GmParamGlue252
import GmMatrixTopology257
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmPatchRegion263
theorem patch_region263
    (hjump : ∀ (i : Fin 5) (n : Fin 3 → ℤ) (y : ℝ), 0 < y →
      mult i (kPlus n y y) n y - mult i (kMinus n y y) n y = mult i 1 n y)
    (hJ : ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ,
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ))
    (hW : Summable (fun n : Fin 3 → ℤ => (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ)))
    (c : ℝ) (hc : 0 < c) (hc2 : c < 2) (i : Fin 5) :
    let a : ℝ × ℝ → (Fin 3 → ℤ) → M24 := fun p m =>
      mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1
    let R : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c}
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → M24 := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → M24 := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    (∀ p ∈ R, ∀ (k : Fin 3) (r : Fin 3 → ℝ), dj k r ≠ 0 → G (p, r) = Q k p r) ∧
      ContinuousOn G (R ×ˢ {r : Fin 3 → ℝ | ∃ k : Fin 3, dj k r ≠ 0}) := by
  intro a R Q G
  have hR : R ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    intro p hp
    exact ⟨lt_of_lt_of_le hc hp.1, lt_of_lt_of_le hc hp.2.2.1⟩
  have hcont0 : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      ContinuousOn (fun p => Nat.iterate (diff j) 6 (a p) n) R := by
    intro j n
    exact (GmDiagPaste255.sixth_paste255
      GmKernelContinuity251.mult_kPlus_continuousOn251
      GmKernelContinuity251.mult_kMinus_continuousOn251
      (fun i j y hy => GmEqualHeight251.equal_height_sixth251 hjump i j y hy)
      i j n).mono hR
  let g0 : ℝ × ℝ → (Fin 3 → ℝ) → M24 := fun p r => F216 (a p) r
  let F0 : ((Fin 3 → ℤ) → M24) → (Fin 3 → ℝ) → M24 := F216
  let smul0 : ℂ → M24 → M24 := fun z X => z • X
  let diff0 : Fin 3 → ((Fin 3 → ℤ) → M24) → (Fin 3 → ℤ) → M24 := diff
  obtain ⟨C, hC, hb⟩ := hJ c hc hc2
  letI : NormedAddCommGroup M24 := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℂ M24 := Matrix.linftyOpNormedSpace
  haveI : CompleteSpace M24 := FiniteDimensional.complete ℂ M24
  -- Default operations fixed before letI are definitionally the local operations.
  have seamF (b : (Fin 3 → ℤ) → M24) (r : Fin 3 → ℝ) :
      F216 b r = F0 b r := by rfl
  have seamS (z : ℂ) (X : M24) :
      z • X = smul0 z X := by rfl
  have seamD (k : Fin 3) (b : (Fin 3 → ℤ) → M24) :
      diff k b = diff0 k b := by rfl
  have hcont (j : Fin 3) (n : Fin 3 → ℤ) :
      ContinuousOn (fun p => Nat.iterate (diff j) 6 (a p) n) R :=
    GmMatrixTopology257.continuousOn_linfty_of_matrix257 _ R (hcont0 j n)
  have hu := hW.mul_left C
  have hall (p : ℝ × ℝ) (hp : p ∈ R) (j : Fin 3) (n : Fin 3 → ℤ) :
      ‖Nat.iterate (diff j) 6 (a p) n‖ ≤
        C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ) :=
    hb i j p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 n
  have h := GmParamGlue252.param_glue252 R a
    (fun n => C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ))
    g0 hcont hu hall
  exact ⟨h.1, GmMatrixTopology257.continuousOn_matrix_of_linfty257 _ _ h.2⟩

end GmPatchRegion263
