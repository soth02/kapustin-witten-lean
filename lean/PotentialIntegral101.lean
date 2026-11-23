/-
Packet 101 -- **P101, reduced to the two R-matrix clauses.**

Three of the four premises of `potential_integral_of_suppliers101` are discharged
UNCONDITIONALLY here:

  lane B  `sSum_integrable101`          -- actual S mixed sum, no premise
  lane C  `mass_integrable101`          -- literal unweighted mass, no premise
  lane C  `mass_div_p_integrable101`    -- the p-weighted mass, no premise

Lane A delivered its R quadratic sum as a REDUCTION, `rSum_integrable101_of`,
carrying two named clauses about the coefficient block `R096` alone:

  R1  hcontR : ∀ i j, ContinuousOn (fun h => R096 h i j) (Ioo 0 1)
  R2  hRb    : ∀ ρ, 0 < ρ → ρ < 1 → ∃ MR, ∀ i j, ∀ h ∈ Ioo ρ 1,
                 p096 h * |R096 h i j| ≤ MR

so those two, and ONLY those two, survive below.  They are generic intermediate
hypotheses that this packet did NOT discharge; by the frozen plan's own standard
that makes this PARTIAL delivery of P101, and it is reported as such.  Nothing
else is assumed: no decay, profile bound, positivity, ClassT membership, endpoint
limit or density identity appears, and the original hypotheses are unchanged.

All set integrals are against Lebesgue volume on the same `I101 = Set.Ioo 0 1`.
-/
import PotentialJoin101
import RIntegrability101
import SIntegrability101
import MassIntegrability101

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotentialIntegral101

open KWInteger084
open KWData086

/-- The two surviving clauses, named once so the reviewer can see there are
exactly two and that both mention `R096` and nothing else. -/
def RClauses101 : Prop :=
  (∀ i j : Fin 24, ContinuousOn (fun h : ℝ => KWPhysK2096.R096 h i j) (Set.Ioo (0:ℝ) 1))
  ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ MR : ℝ, ∀ (i j : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      KWPhysK2096.p096 h * |KWPhysK2096.R096 h i j| ≤ MR)

/-- **P101, reduced.**  For the original core pair, radius and integer mode law
with `2 ≤ n`, and given ONLY the two `R096` clauses: the actual potential and its
`((n-2)^2/p) * mass` margin are each Lebesgue integrable on `Ioo 0 1`, and the
margin integral is a lower bound for the potential integral. -/
theorem actual_potential_integral101 (hRc : RClauses101)
    (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (potential101 n q r) I101 ∧
    MeasureTheory.IntegrableOn (margin101 n q r) I101 ∧
    (∫ h in I101, margin101 n q r h) ≤ (∫ h in I101, potential101 n q r h) := by
  obtain ⟨hV, hL, hle, -⟩ :=
    potential_integral_of_suppliers101 n hn q r
      (rSum_integrable101_of n q hq r hr hn hm hRc.1 hRc.2)
      (sSum_integrable101 n q hq r hr hn hm)
      (mass_integrable101 n q hq r hr hn hm)
      (mass_div_p_integrable101 n q hq r hr hn hm)
  exact ⟨hV, hL, hle⟩

/-- **Required export (reduced).**  The actual potential integral is nonnegative. -/
theorem actual_potential_integral_nonneg101 (hRc : RClauses101)
    (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    0 ≤ ∫ h in I101, potential101 n q r h :=
  (potential_integral_of_suppliers101 n hn q r
    (rSum_integrable101_of n q hq r hr hn hm hRc.1 hRc.2)
    (sSum_integrable101 n q hq r hr hn hm)
    (mass_integrable101 n q hq r hr hn hm)
    (mass_div_p_integrable101 n q hq r hr hn hm)).2.2.2

/-- **Unconditional corollary (no R clause).**  The S mixed sum and the two mass
integrals need no premise at all, so the `((n^2/p) + 2) * mass + 2n * S` part of
the potential -- everything except the R quadratic sum -- is unconditionally
integrable on `Ioo 0 1` under the original hypotheses alone. -/
theorem potential_minus_R_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn
      (fun h => ((n : ℝ) ^ 2 / KWPhysK2096.p096 h + 2) * mass101 q r h
        + 2 * (n : ℝ) * sSum101 q r h) I101 :=
  (massTerm_integrable101 n q hq r hr hn hm).add
    ((sSum_integrable101 n q hq r hr hn hm).const_mul (2 * (n : ℝ)))

end KWPotentialIntegral101
