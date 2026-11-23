import GmPatchRegion263
import GmSepGlue262
import GmFourierContinuity249
import GmDomGlue264
import GmSepAgree264
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmHcandDom265
theorem hcand_dom265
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
    (i : Fin 5)
    (hsep : ∀ c h0 : ℝ, 0 < c → c < 2 → 0 < h0 →
      ContinuousOn
        (fun q : (ℝ × ℝ) × (Fin 3 → ℝ) =>
          F216 (fun n : Fin 3 → ℤ =>
            mult i (if q.1.2 ≤ q.1.1 then kPlus n q.1.1 q.1.2
              else kMinus n q.1.1 q.1.2) n q.1.1) q.2)
        ({p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧
            h0 ≤ |p.1 - p.2|} ×ˢ Set.univ)) :
    let a : ℝ × ℝ → (Fin 3 → ℤ) → M24 := fun p m =>
      mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → M24 := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → M24 := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    (∀ p : ℝ × ℝ, 0 < p.1 → p.1 < 4 → 0 < p.2 → p.2 < 4 →
        ∀ (k : Fin 3) (r : Fin 3 → ℝ), dj k r ≠ 0 → G (p, r) = Q k p r) ∧
      (∀ q ∈ ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧ p.1 ≠ p.2} ×ˢ
          (Set.univ : Set (Fin 3 → ℝ))), G q = F216 (a q.1) q.2) ∧
      ContinuousOn G
        {q : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ k : Fin 3, dj k q.2 ≠ 0) ∨ q.1.1 ≠ q.1.2) ∧
          0 < q.1.1 ∧ q.1.1 < 4 ∧ 0 < q.1.2 ∧ q.1.2 < 4} := by
  intro a Q G
  have hp (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :=
    GmPatchRegion263.patch_region263 hjump hJ hW c hc hc2 i
  have hagree := GmSepAgree264.sep_agree264 i
  refine ⟨?_, hagree, ?_⟩
  · intro p hy hy4 hs hs4 k r hk
    let d := min (min p.1 (4 - p.1)) (min p.2 (4 - p.2))
    have hd : 0 < d := lt_min (lt_min hy (by linarith)) (lt_min hs (by linarith))
    have hdy : d ≤ p.1 := (min_le_left _ _).trans (min_le_left _ _)
    have hdy4 : d ≤ 4 - p.1 := (min_le_left _ _).trans (min_le_right _ _)
    have hds : d ≤ p.2 := (min_le_right _ _).trans (min_le_left _ _)
    have hds4 : d ≤ 4 - p.2 := (min_le_right _ _).trans (min_le_right _ _)
    exact (hp (d / 2) (by linarith) (by linarith)).1 p
      ⟨by linarith, by linarith, by linarith, by linarith⟩ k r hk
  · let P : Set (Fin 3 → ℝ) := {r | ∃ k : Fin 3, dj k r ≠ 0}
    have hP : IsOpen P := by
      have heq : P = ⋃ k : Fin 3, {r | dj k r ≠ 0} := by ext r; simp [P]
      rw [heq]
      exact isOpen_iUnion (fun k => isOpen_ne_fun
        (GmFourierContinuity249.continuous_dj249 k) continuous_const)
    exact GmDomGlue264.dom_glue264 G (fun q => F216 (a q.1) q.2) P hP
      (fun c hc hc2 => (hp c hc hc2).2)
      (GmSepGlue262.sep_glue262 _ hsep) hagree

end GmHcandDom265
