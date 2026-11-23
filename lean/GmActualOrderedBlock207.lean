import GmOrderedEstimate207
import GmLiteralFiniteMatrix202
import GmOffDiagSym159
import GmAffineEntrySumNorm1301
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmActualOrderedBlock207
theorem actual_ordered_block_sixjet207 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
      ∀ ξ : Fin 3 → ℝ, ∀ j : Fin 3,
        let r : ℝ := Real.sqrt (∑ k : Fin 3, (ξ k)^2);
        1 ≤ r →
        let η : ℝ → Fin 3 → ℝ := fun t k => ξ k + (if k = j then t else 0);
        let ρ : ℝ → ℝ := fun t => Real.sqrt (∑ k : Fin 3, (η t k)^2);
        let T : ℝ → M24 := fun t =>
          (((ρ t)⁻¹ : ℝ) : ℂ) •
            ((-Complex.I) • ∑ k : Fin 3, ((η t k : ℝ) : ℂ) • Jc k);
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
        (∀ h k : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t h k) 0) ∧
        ∀ m : ℕ, m ≤ 6 →
          GmAffineEntrySumNorm1301.N (GmAffineEntrySumNorm1301.J m K) ≤
            C * (r⁻¹)^m * Real.exp (-(|y-s| * r) / 2) := by
  intro c hc hc2
  obtain ⟨C, hC, h⟩ := block_estimate c hc hc2
  refine ⟨C, hC, ?_⟩
  intro a ha y s hy hy' hs hs' β hβ ξ j
  dsimp only
  intro hr
  exact h a ha y s hy hy' hs hs' β hβ ξ j hr
end GmActualOrderedBlock207
