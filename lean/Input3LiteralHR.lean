import GmLiteralCont275
import GmOffDiagJump166
import GmLatticeJoin263
import GmHighLattice248
import GmLatticeSegmentTransport244
import GmLatticeSampleBinding244
import Input3HRWeights
import Input3HRGuard
import Input3HRSegment
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace Input3LiteralHR

/-- On each closed interior height band, a single constant works for each of the five rows, three directions and all integer frequencies, with the induced matrix infinity norm. -/
theorem all_lattice_sixth :
    ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ,
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ) := by
  exact GmLatticeJoin263.all_lattice_sixth263
    (GmHighLattice248.high_lattice_of_hyps248
      GmLatticeSegmentTransport244.iterate_diff_segment244
      GmLatticeSegmentTransport244.iterate_segment_add244
      Input3HRGuard.sample_ne_zero244
      Input3HRGuard.xi_shift244
      Input3HRGuard.lam_large244
      Input3HRGuard.segment_radius244
      Input3HRGuard.weight_le_lam244
      GmLatticeSampleBinding244.lattice_sample_binding244
      Input3HRSegment.actual_segment_difference224)

/-- Continuity of the literal period-six real candidate in its original interior domain. -/
theorem literal_hr_cont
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
  refine GmLiteralCont275.literal_hr_cont272 GmOffDiagJump166.jump_mult166 ?_
    Input3HRWeights.weight_summable i
  exact all_lattice_sixth

end Input3LiteralHR
