/-
Packet 102 -- **the two actual R coefficient clauses, unconditional.**

Lane A supplies raw-table continuity, lane C the universal table-to-family
correspondence, lane B the weighted scalar estimate.  The accepted, unconditional
bridge `KWPhysicalBridge098.R096_eq_Rtab098_all` transports both to the ACTUAL
derivative-defined block `R096 = H096 - B096'`.  Nothing is assumed: the
hypotheses of `KWActualJoin102`'s conditional statements are discharged here.
-/
import ActualJoin102
import RContinuity102
import RFamilyBound102
import RFamilyDispatch102

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRActual102

open KWRFamily102 KWPhysK2096 KWSparse097 KWInteger084

/-- Lane B, eta-expanded to the join's explicit-binder interface. -/
theorem familyBound102 : ∀ ρ h s x : ℝ, 0 < ρ → ρ < h → h < 1 → 0 < s →
    h ^ 2 + s ^ 2 = 1 → RFamily102 h s x → (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2 :=
  fun _ _ _ _ hr0 hrh hh1 hs0 hps hx => KWRBound102.family_weighted_bound102 hr0 hrh hh1 hs0 hps hx

/-- Lane C, eta-expanded to the join's explicit-binder interface. -/
theorem tableFamily102 : ∀ h : ℝ, 0 < h → h < 1 → ∀ i j : Fin 24,
    RFamily102 h (sq096 h) (Rtab097 h i j) :=
  fun _ h0 h1 i j => KWRDispatch102.rtab_family102 h0 h1 i j

/-- **R1, unconditional.**  Every entry of the ACTUAL `R096` block is continuous
on the open interval `Ioo 0 1`. -/
theorem r_continuous102 :
    ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => R096 h i j) (Set.Ioo (0:ℝ) 1) :=
  KWActualJoin102.r_continuous102_of KWRCont102.rtab_continuousOn102

/-- **R2, unconditional.**  On every pole interval `Ioo ρ 1` the `p096`-weighted
entries of the ACTUAL `R096` block are uniformly bounded, by `4 + 2/ρ^2`. -/
theorem r_weighted_bound102 :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ MR : ℝ, ∀ (i j : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      p096 h * |R096 h i j| ≤ MR :=
  KWActualJoin102.r_weighted_bound102_of familyBound102 tableFamily102

/-- **Both accepted-101 R clauses, unconditional.** -/
theorem r_clauses102 : KWPotentialIntegral101.RClauses101 :=
  ⟨r_continuous102, r_weighted_bound102⟩

/-- **The actual `R` quadratic sum is Lebesgue integrable on `Ioo 0 1`** under the
original hypotheses alone. -/
theorem rSum_integrable102 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (KWPotentialIntegral101.rSum101 q r)
      KWPotentialIntegral101.I101 :=
  KWPotentialIntegral101.rSum_integrable101_of n q hq r hr hn hm r_clauses102.1 r_clauses102.2

end KWRActual102
