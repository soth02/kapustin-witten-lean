import GmHcandDom265
import GmLiftHR270
import GmSeparated258
import GmKernelContinuity251
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmLiteralCont275
theorem literal_hr_cont272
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
    (i : Fin 5) :
    let a : ℝ × ℝ → (Fin 3 → ℤ) → M24 := fun p m =>
      mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → M24 := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → M24 := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    let HR : (Fin 3 → ℝ) → ℝ → ℝ → Matrix (Fin 24) (Fin 24) ℝ := fun r y s =>
      (G ((y, s), r)).map Complex.re
    ContinuousOn (fun x : (ℝ × ℝ) × (Fin 3 → ℝ) => HR x.2 x.1.1 x.1.2)
      {x : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ j : Fin 3, ¬ ∃ k : ℤ, x.2 j = 6 * (k : ℝ)) ∨ x.1.1 ≠ x.1.2) ∧
        0 < x.1.1 ∧ x.1.1 < 4 ∧ 0 < x.1.2 ∧ x.1.2 < 4} := by
  intro a Q G HR
  have hsep := fun (c h0 : ℝ) (hc : 0 < c) (hc2 : c < 2) (hh : 0 < h0) =>
    GmSeparated258.sep_piece258
      GmKernelContinuity251.mult_kPlus_continuousOn251
      GmKernelContinuity251.mult_kMinus_continuousOn251 c h0 hc hc2 hh i
  have hGC := (GmHcandDom265.hcand_dom265 hjump hJ hW i hsep).2.2
  exact GmLiftHR270.hr_cont270 G hGC HR (fun _ _ _ => rfl)
end GmLiteralCont275
