import SegmentHelpers224
import GmDifferenceTower223
import GmActualFiveRows211
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import GmFiveRowTransfer211
import GmActualOrderedBlock207
import GmAffineEntrySumNorm1301
import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
/-! This guarded segment application reuses the reviewed SegmentHelpers224 and the actual five-row sixth jets. The proof is reproduced from GmActualSegment224. -/
open GmActualSegment224
namespace Input3HRSegment
theorem actual_segment_difference224 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
      ∀ ξ : Fin 3 → ℝ, ∀ j : Fin 3,
      ∀ h R : ℝ, 0 < h → 1 ≤ R →
        let r : ℝ := Real.sqrt (∑ k : Fin 3, (ξ k)^2);
        1 ≤ r →
        let η : ℝ → Fin 3 → ℝ := fun t k => ξ k + (if k = j then t else 0);
        let ρ : ℝ → ℝ := fun t => Real.sqrt (∑ k : Fin 3, (η t k)^2);
        let H : ℝ → M24 := fun t =>
          (-Complex.I) • ∑ k : Fin 3, ((η t k : ℝ) : ℂ) • Jc k;
        let T : ℝ → M24 := fun t => (((ρ t)⁻¹ : ℝ) : ℂ) • H t;
        let fpp : ℝ → ℝ := fun v => if β then
          Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
          else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v;
        let fpm : ℝ → ℝ := fun v => if β then
          -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
          else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v;
        let fmp : ℝ → ℝ := fun v => if β then
          Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
          else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v;
        let fmm : ℝ → ℝ := fun v => if β then
          -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
          else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v;
        let K : ℝ → M24 := fun t =>
          (fpp (ρ t) : ℂ) • Ec (a : ℤ) +
          (fpm (ρ t) : ℂ) • (Ec (a : ℤ) * T t) +
          (fmp (ρ t) : ℂ) • (T t * Ec (a : ℤ)) +
          (fmm (ρ t) : ℂ) • Ec (-(a : ℤ));
        let Q : Fin 5 → ℝ → M24 := fun i t =>
          if i = 0 then K t
          else if i = 1 then (Complex.I * ((y * η t 0 : ℝ) : ℂ)) • K t
          else if i = 2 then (Complex.I * ((y * η t 1 : ℝ) : ℂ)) • K t
          else if i = 3 then (Complex.I * ((y * η t 2 : ℝ) : ℂ)) • K t
          else (Ac + (y : ℂ) • H t) * K t;
        (∀ t : ℝ, t ∈ Set.Icc 0 (6 * h) → R ≤ ρ t) →
        ∀ i : Fin 5,
          GmAffineEntrySumNorm1301.N
            (Nat.iterate
              (fun g : ℝ → M24 => fun t : ℝ => g (t + h) - g t)
              6 (Q i) 0) ≤
            C * h ^ 6 * (R⁻¹) ^ 5 *
              Real.exp (-(|y - s| * R) / 2) := by
  intro c hc hc2
  obtain ⟨C, hC, sup⟩ := GmActualFiveRows211.actual_five_rows_sixjet211 c hc hc2
  refine ⟨576*C, by positivity, ?_⟩
  intro a ha y s hy hy' hs hs' β hβ ξ j h R hh hR
  dsimp only
  intro hr
  change (∀ t ∈ Set.Icc 0 (6*h), R ≤ radius (shift ξ j t)) → _
  intro guard i
  change GmAffineEntrySumNorm1301.N
    (Nat.iterate (fun g : ℝ → M24 => fun t => g (t+h)-g t) 6
      (rowCurve a y s β ξ j i) 0) ≤ _
  let Q := rowCurve a y s β ξ j i
  let M := C * (R⁻¹)^5 * Real.exp (-(|y-s| * R)/2)
  have local_data (t : ℝ) (ht : t ∈ Set.Icc 0 (6*h)) :
      (∀ p q, ContDiffAt ℝ 6 (fun u => Q u p q) t) ∧
      (∀ p q, ‖iteratedDeriv 6 (fun u => Q u p q) t‖ ≤ M) := by
    have rt : 1 ≤ radius (shift ξ j t) := hR.trans (guard t ht)
    have hd := sup a ha y s hy hy' hs hs' β hβ (shift ξ j t) j rt i
    change (∀ p q, ContDiffAt ℝ 6
      (fun u => rowCurve a y s β (shift ξ j t) j i u p q) 0) ∧
      (∀ m : ℕ, m ≤ 6 → GmAffineEntrySumNorm1301.N
        (GmAffineEntrySumNorm1301.J m (rowCurve a y s β (shift ξ j t) j i)) ≤
        C * (radius (shift ξ j t) * (radius (shift ξ j t))⁻¹^m) *
          Real.exp (-(|y-s| * radius (shift ξ j t))/2)) at hd
    rw [row_translate] at hd
    constructor
    · intro p q
      exact smooth_unshift (fun u => Q u p q) t (hd.1 p q)
    · intro p q
      have hn : ‖iteratedDeriv 6 (fun u => Q u p q) t‖ ≤
          GmAffineEntrySumNorm1301.N (GmAffineEntrySumNorm1301.J 6 (fun u => Q (t+u))) := by
        exact entry_jet_le Q t p q
      exact hn.trans ((hd.2 6 (by omega)).trans
        (radius_decay C R _ _ hC.le hR (guard t ht) (abs_nonneg _)))
  have assembled := segment_assembly Q h M hh (by dsimp [M]; positivity)
    (fun t ht => (local_data t ht).1) (fun t ht => (local_data t ht).2)
  convert assembled using 1
  dsimp [M]
  ring
end Input3HRSegment
