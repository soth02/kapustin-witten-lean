import GmLatticeHelpers213
import GmOffDiagOverlap159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmLatticeSampleBinding244
theorem lattice_sample_binding244 :
    ∀ (y s : ℝ) (m : Fin 3 → ℤ), m ≠ 0 →
    ∀ (ξ : Fin 3 → ℝ), ξ = xi m → ∀ i : Fin 5,
      let β : Bool := decide (s ≤ y);
      let ρ : ℝ := Real.sqrt (∑ k : Fin 3, (ξ k)^2);
      let H : M24 := (-Complex.I) • ∑ k : Fin 3, ((ξ k : ℝ) : ℂ) • Jc k;
      let T : M24 := ((ρ⁻¹ : ℝ) : ℂ) • H;
      let fpp : ℕ → ℝ → ℝ := fun a v => if β then
        Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
        else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v;
      let fpm : ℕ → ℝ → ℝ := fun a v => if β then
        -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
        else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v;
      let fmp : ℕ → ℝ → ℝ := fun a v => if β then
        Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
        else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v;
      let fmm : ℕ → ℝ → ℝ := fun a v => if β then
        -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
        else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v;
      let K : ℕ → M24 := fun a =>
        (fpp a ρ : ℂ) • Ec (a : ℤ) +
        (fpm a ρ : ℂ) • (Ec (a : ℤ) * T) +
        (fmp a ρ : ℂ) • (T * Ec (a : ℤ)) +
        (fmm a ρ : ℂ) • Ec (-(a : ℤ));
      let Q : ℕ → M24 := fun a =>
        if i = 0 then K a
        else if i = 1 then (Complex.I * ((y * ξ 0 : ℝ) : ℂ)) • K a
        else if i = 2 then (Complex.I * ((y * ξ 1 : ℝ) : ℂ)) • K a
        else if i = 3 then (Complex.I * ((y * ξ 2 : ℝ) : ℂ)) • K a
        else (Ac + (y : ℂ) • H) * K a;
      mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y = Q 1 + Q 2 := by
  intro y s m hm freq hfreq i
  subst freq
  dsimp only
  by_cases hsy : s ≤ y
  · simp only [hsy, decide_true, if_true]
    rw [(branch159 m hm y s).1, GmLatticeValues213.mult_add]
    rfl
  · simp only [hsy, decide_false, Bool.false_eq_true, if_false]
    rw [(branch159 m hm y s).2, GmLatticeValues213.mult_add]
    rfl
end GmLatticeSampleBinding244
