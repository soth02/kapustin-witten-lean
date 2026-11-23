import MWLitFiniteRangeApplication914
import MWLitInputChartDetermination891
import MWLitLprimeCLM775
set_option autoImplicit false
open scoped BigOperators

/-!
# MWLitL8CshellLeanTwin1192 (MW U-S2-2: Lean twin of the accepted Written C_shell RECON / L8END)

Producer module for card MW-LIT-D23-INV-SP-L8-L8PROP-CSHELL-LEAN-TWIN-1192-Lean. It ports the accepted
Written RECON (a), corollary (a') and L8END (b) of job mwlit-l8cshell-1176-9403c1 to Lean, on the accepted
objects `KWXprimeU1.Xprime`, `KWHmu396.Tq 0 0`, `MWLitSpModeContract784.modeProjFun`, `KWMW268.Q0box 0`
(through the 914/891/775 producer modules), `MWLitFiniteRangeApplication914.IsFinX` and
`MWLitLprimeCLM775.Lprime` / `LprimeLin`.

The Written895 projection hypothesis `hI2`, the finite-sum bound `l8_actual` (Written 918/920) and `0 ≤ C`
stay explicit hypotheses: no Lean witness of the Written895 tuple exists. Nothing here proves invertibility,
Fredholmness or any statement at the literal constant `C_shell`.

Imports exactly the three accepted producer modules; never the review probe (rule 12).
-/

namespace MWLitL8CshellLeanTwin1192

/-- RECON (statement (a)), with the 914 hI2 binder verbatim (914 src:158-161). -/
theorem reconShell1192
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (hI2 : ∀ n u, Set.EqOn (KWHmu396.Tq 0 0 (PiX n u).val)
      (MWLitSpModeContract784.modeProjFun n (KWHmu396.Tq 0 0 u.val))
      (KWMW268.Q0box 0))
    (u : KWXprimeU1.Xprime) (R : Finset (Fin 3 → ℤ))
    (hR : Set.EqOn (KWHmu396.Tq 0 0 u.val)
      (fun p => ∑ r ∈ R, MWLitSpModeContract784.modeProjFun r
        (KWHmu396.Tq 0 0 u.val) p) (KWMW268.Q0box 0)) :
    u = ∑ r ∈ R, PiX r u := by
  -- Charts agree on the open box Q0box 0, so 891 chart determination identifies the two elements.
  refine MWLitInputChartDetermination891.xprime_eq_of_chart u (∑ r ∈ R, PiX r u) ?_
  intro p hp
  calc KWHmu396.Tq 0 0 u.val p
      = ∑ r ∈ R, MWLitSpModeContract784.modeProjFun r (KWHmu396.Tq 0 0 u.val) p := hR hp
    _ = ∑ r ∈ R, KWHmu396.Tq 0 0 (PiX r u).val p :=
        Finset.sum_congr rfl (fun r _ => (hI2 r u hp).symm)
    _ = KWHmu396.Tq 0 0 (∑ r ∈ R, PiX r u).val p :=
        (MWLitFiniteRangeApplication914.chart_sum_apply R (fun r => PiX r u) p).symm

/-- Corollary (a'): IsFinX membership gives the finite-sum form. -/
theorem isFinX_imp_sumShell1192
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (hI2 : ∀ n u, Set.EqOn (KWHmu396.Tq 0 0 (PiX n u).val)
      (MWLitSpModeContract784.modeProjFun n (KWHmu396.Tq 0 0 u.val))
      (KWMW268.Q0box 0))
    (u : KWXprimeU1.Xprime) (hu : MWLitFiniteRangeApplication914.IsFinX u) :
    ∃ (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → KWXprimeU1.Xprime),
      u = ∑ n ∈ S, PiX n (w n) := by
  rcases hu with ⟨R, hR⟩
  -- S := R, w := const u: the same R, with the same multiplicity on both sides.
  exact ⟨R, fun _ => u, reconShell1192 PiX hI2 u R hR⟩

/-- The 775 I7 interface (775 CONTRACT:87) at the 914 `IsFinX` (1173 REVIEW:84) and 775 `Lprime`. -/
def L8PropShell1192 (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u : KWXprimeU1.Xprime, MWLitFiniteRangeApplication914.IsFinX u →
    ‖u‖ ≤ C * ‖MWLitLprimeCLM775.Lprime u‖

/-- L8END (statement (b)) with C abstract: any finite-sum bound at `L = LprimeLin` with a constant
fixed before `S, w` yields `L8PropShell1192 C`. -/
theorem l8endShell1192
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (hI2 : ∀ n u, Set.EqOn (KWHmu396.Tq 0 0 (PiX n u).val)
      (MWLitSpModeContract784.modeProjFun n (KWHmu396.Tq 0 0 u.val))
      (KWMW268.Q0box 0))
    (C : ℝ) (hC : 0 ≤ C)
    (l8_actual : ∀ (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → KWXprimeU1.Xprime),
      ‖∑ n ∈ S, PiX n (w n)‖ ≤
        C * ‖MWLitLprimeCLM775.LprimeLin (∑ n ∈ S, PiX n (w n))‖) :
    L8PropShell1192 C := by
  refine ⟨hC, ?_⟩
  intro u hu
  rcases hu with ⟨R, hR⟩
  have hrec : u = ∑ r ∈ R, PiX r u := reconShell1192 PiX hI2 u R hR
  -- the accepted finite-sum bound at S := R, w := const u (C was fixed before S, w)
  have hb : ‖∑ r ∈ R, PiX r u‖ ≤ C * ‖MWLitLprimeCLM775.LprimeLin (∑ r ∈ R, PiX r u)‖ :=
    l8_actual R (fun _ => u)
  rw [← hrec] at hb
  -- `Lprime` is the continuous packaging of `LprimeLin` (775): equal on every input by `rfl`.
  have hL : MWLitLprimeCLM775.Lprime u = MWLitLprimeCLM775.LprimeLin u := rfl
  rw [hL]
  exact hb

end MWLitL8CshellLeanTwin1192
