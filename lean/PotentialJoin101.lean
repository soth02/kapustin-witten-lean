/-
Packet 101 -- the parent join, hypothesis-first.

Everything in P101 EXCEPT the three lane integrability facts is discharged here:
the pointwise comparison (accepted 100), the split of `potential101` into its
three literal pieces, positivity of `p` on the interior, nonnegativity of the
margin, and the two integral passages.

The four premises below are EXACTLY the lane deliverables:
  hR  -- lane A, the actual R quadratic sum
  hS  -- lane B, the actual S mixed sum
  hM  -- lane C, the literal unweighted mass
  hMp -- lane C, the `p`-weighted mass
No positivity, decay, continuity, ClassT, endpoint or density premise appears.
-/
import IntegralData101

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotentialIntegral101

open Finset
open KWInteger084
open KWData086

theorem I101_eq : I101 = Set.Ioo (0 : ℝ) 1 := rfl

theorem measurableSet_I101 : MeasurableSet I101 := measurableSet_Ioo

/-- `p = 1 - h^2` is positive on the open interior. -/
theorem p_pos101 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < KWPhysK2096.p096 h := by
  show (0:ℝ) < 1 - h ^ 2
  nlinarith

/-- The margin is pointwise nonnegative on the interior. -/
theorem margin_nonneg101 (n : ℤ) (q : Pair084) (r : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ margin101 n q r h := by
  unfold margin101
  exact mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt (p_pos101 h0 h1)))
    (mass_nonneg101 q r h)

/-- **The accepted 100 pointwise inequality at the ACTUAL original fields.**
No new premise: `actual_potential_lower100` is unconditional in `u, v`. -/
theorem margin_le_potential101 (n : ℤ) (hn : 2 ≤ n) (q : Pair084) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) :
    margin101 n q r h ≤ potential101 n q r h :=
  KWPotential100.actual_potential_lower100 (n : ℝ) h (by exact_mod_cast hn) h0 h1
    (uMer086 q r h) (vMer086 q r h)

/-- The split actually consumed: the `(n^2/p + 2)` coefficient is separated into
an `n^2 * (mass/p)` part and a plain `2 * mass` part. -/
theorem potential_split_div101 (n : ℤ) (q : Pair084) (r h : ℝ) :
    potential101 n q r h
      = rSum101 q r h
        + ((n : ℝ) ^ 2 * (mass101 q r h / KWPhysK2096.p096 h) + 2 * mass101 q r h)
        + 2 * (n : ℝ) * sSum101 q r h := by
  rw [potential_split101]; ring

/-- **P101, hypothesis-first.**  The conjunction of the two integrabilities, the
integral comparison and the nonnegative potential integral, from the three lane
suppliers and `2 ≤ n` alone. -/
theorem potential_integral_of_suppliers101 (n : ℤ) (hn : 2 ≤ n) (q : Pair084) (r : ℝ)
    (hR : MeasureTheory.IntegrableOn (rSum101 q r) I101)
    (hS : MeasureTheory.IntegrableOn (sSum101 q r) I101)
    (hM : MeasureTheory.IntegrableOn (mass101 q r) I101)
    (hMp : MeasureTheory.IntegrableOn
      (fun h => mass101 q r h / KWPhysK2096.p096 h) I101) :
    MeasureTheory.IntegrableOn (potential101 n q r) I101 ∧
    MeasureTheory.IntegrableOn (margin101 n q r) I101 ∧
    (∫ h in I101, margin101 n q r h) ≤ (∫ h in I101, potential101 n q r h) ∧
    0 ≤ ∫ h in I101, potential101 n q r h := by
  have hVfun : potential101 n q r
      = fun h => rSum101 q r h
          + ((n : ℝ) ^ 2 * (mass101 q r h / KWPhysK2096.p096 h) + 2 * mass101 q r h)
          + 2 * (n : ℝ) * sSum101 q r h :=
    funext (fun h => potential_split_div101 n q r h)
  have hLfun : margin101 n q r
      = fun h => ((n : ℝ) - 2) ^ 2 * (mass101 q r h / KWPhysK2096.p096 h) :=
    funext (fun h => margin_eq101 n q r h)
  have hV : MeasureTheory.IntegrableOn (potential101 n q r) I101 := by
    rw [hVfun]
    exact ((hR.add ((hMp.const_mul ((n : ℝ) ^ 2)).add (hM.const_mul 2))).add
      (hS.const_mul (2 * (n : ℝ))))
  have hL : MeasureTheory.IntegrableOn (margin101 n q r) I101 := by
    rw [hLfun]; exact hMp.const_mul (((n : ℝ) - 2) ^ 2)
  have hle : (∫ h in I101, margin101 n q r h) ≤ (∫ h in I101, potential101 n q r h) := by
    refine MeasureTheory.setIntegral_mono_on hL hV measurableSet_I101 ?_
    intro x hx
    exact margin_le_potential101 n hn q r hx.1 hx.2
  have hL0 : 0 ≤ ∫ h in I101, margin101 n q r h := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_I101 ?_
    intro x hx
    exact margin_nonneg101 n q r hx.1 hx.2
  exact ⟨hV, hL, hle, le_trans hL0 hle⟩

end KWPotentialIntegral101
