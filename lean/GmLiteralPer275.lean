import GmSixPeriodic265
import GmLiftHR270
import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmLiteralPer275
theorem literal_hr_per272 (i : Fin 5) :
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
    ∀ (r : Fin 3 → ℝ) (y s : ℝ) (k : Fin 3),
      HR (r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) y s = HR r y s ∧
        HR (r - (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) y s = HR r y s := by
  intro a Q G HR
  exact GmLiftHR270.hr_per270 G (GmSixPeriodic265.G_six_periodic265 a) HR (fun _ _ _ => rfl)
end GmLiteralPer275
