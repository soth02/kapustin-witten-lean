/-
Packet 101, lane C.  Integrability on `I101 = Ioo 0 1` of the UNWEIGHTED
Euclidean mass `mass101 = mass100 (uMer086 …) (vMer086 …)` and of the
`p096`-divided mass.  The only supplier is
`KWHighJoin093.high_mode_actual_admission093`, unpacked exactly as in
`ActualIntegrals004.lean`; the criterion is the accepted
`KWIntegrability004.integrableOn_Ioo01_of_collar_bound004`.

This is NOT `KWIntegrability004.massEnergy004` (which carries the non-unit Gram
weight `gram004`); no definitional identification with it is claimed anywhere.

The analysis is done once, for ABSTRACT fields `u v : ℝ → Fin 24 → ℝ`, so that
no large actual definition is ever forced through `whnf`.
-/
import IntegralData101

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPotentialIntegral101

open Finset
open KWInteger084
open KWData086

/-- On `Ioo 0 1` the factor `p096 h = 1 - h^2` is strictly positive. -/
theorem p096_pos101 {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) : 0 < KWPhysK2096.p096 h := by
  have h0 : 0 < h := hh.1
  have h1 : h < 1 := hh.2
  unfold KWPhysK2096.p096
  nlinarith [h0, h1]

/-- **Generic collar estimate.**  For abstract fields with the accepted collar
data, both the `Fin 24` square-sum and its `p096`-quotient are integrable on
`Ioo 0 1`.  The pole cancels because `|u|, |v| ≤ C * s093` and `s093 ^ 2 = p096`. -/
theorem sumSq_integrable101_generic (u v : ℝ → Fin 24 → ℝ) (δ C ρ : ℝ)
    (hu : ∀ i : Fin 24, ContinuousOn (fun h : ℝ => u h i) (Set.Ioo (0:ℝ) 1))
    (hv : ∀ i : Fin 24, ContinuousOn (fun h : ℝ => v h i) (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hz : ∀ h ∈ Set.Ioo (0:ℝ) δ, ∀ i : Fin 24, u h i = 0 ∧ v h i = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb : ∀ h ∈ Set.Ioo ρ 1, ∀ i : Fin 24,
        |u h i| ≤ C * KWHigh093.s093 h ∧ |v h i| ≤ C * KWHigh093.s093 h) :
    MeasureTheory.IntegrableOn
        (fun h : ℝ => ∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2)) (Set.Ioo (0:ℝ) 1)
      ∧ MeasureTheory.IntegrableOn
        (fun h : ℝ => (∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2)) / KWPhysK2096.p096 h)
        (Set.Ioo (0:ℝ) 1) := by
  -- continuity of the square-sum
  have hcont : ContinuousOn
      (fun h : ℝ => ∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2)) (Set.Ioo (0:ℝ) 1) :=
    continuousOn_finset_sum Finset.univ fun i _ => ((hu i).pow 2).add ((hv i).pow 2)
  -- nonnegativity
  have hnn : ∀ h : ℝ, 0 ≤ ∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2) := fun h =>
    Finset.sum_nonneg fun i _ => by positivity
  -- vanishing on the collar
  have hzero : ∀ h ∈ Set.Ioo (0:ℝ) δ, (∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2)) = 0 := by
    intro h hh
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hz h hh i).1, (hz h hh i).2]; ring
  -- the tail bound, in the multiplicative form `sum ≤ (48 C^2) * p096`
  have hmul : ∀ h ∈ Set.Ioo ρ 1,
      (∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2)) ≤ (48 * C ^ 2) * KWPhysK2096.p096 h := by
    intro h hx
    have hh0 : 0 < h := lt_trans hρ0 hx.1
    have hp : KWPhysK2096.p096 h = 1 - h ^ 2 := rfl
    have hple : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith [hx.2, hh0]
    have hsnn : (0:ℝ) ≤ KWHigh093.s093 h := Real.sqrt_nonneg _
    have hsq : KWHigh093.s093 h * KWHigh093.s093 h = 1 - h ^ 2 := Real.mul_self_sqrt hple
    have hCs : (C * KWHigh093.s093 h) * (C * KWHigh093.s093 h) = C ^ 2 * (1 - h ^ 2) := by
      rw [show (C * KWHigh093.s093 h) * (C * KWHigh093.s093 h)
            = C ^ 2 * (KWHigh093.s093 h * KWHigh093.s093 h) by ring, hsq]
    have hterm : ∀ i : Fin 24,
        (u h i) ^ 2 + (v h i) ^ 2 ≤ 2 * (C ^ 2 * (1 - h ^ 2)) := by
      intro i
      have hu2 : (u h i) ^ 2 ≤ C ^ 2 * (1 - h ^ 2) := by
        have h1 := mul_self_le_mul_self (abs_nonneg (u h i)) (hb h hx i).1
        rw [abs_mul_abs_self, hCs] at h1
        rw [pow_two]; exact h1
      have hv2 : (v h i) ^ 2 ≤ C ^ 2 * (1 - h ^ 2) := by
        have h1 := mul_self_le_mul_self (abs_nonneg (v h i)) (hb h hx i).2
        rw [abs_mul_abs_self, hCs] at h1
        rw [pow_two]; exact h1
      linarith
    rw [hp]
    calc (∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2))
        ≤ ∑ _i : Fin 24, (2 * (C ^ 2 * (1 - h ^ 2))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (48 * C ^ 2) * (1 - h ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  constructor
  · refine KWIntegrability004.integrableOn_Ioo01_of_collar_bound004
      _ δ ρ (48 * C ^ 2) hδ0 hδ1 hρ0 hρ1 hcont hzero ?_
    intro h hx
    have hh0 : 0 < h := lt_trans hρ0 hx.1
    have hp0 : 0 < KWPhysK2096.p096 h := p096_pos101 ⟨hh0, hx.2⟩
    have hp1 : KWPhysK2096.p096 h ≤ 1 := by
      have : KWPhysK2096.p096 h = 1 - h ^ 2 := rfl
      rw [this]; nlinarith [hh0]
    have hb1 := hmul h hx
    rw [abs_of_nonneg (hnn h)]
    nlinarith [hb1, sq_nonneg C, hp0, hp1]
  · have hpc : ContinuousOn (fun h : ℝ => KWPhysK2096.p096 h) (Set.Ioo (0:ℝ) 1) := by
      have : ContinuousOn (fun h : ℝ => 1 - h ^ 2) (Set.Ioo (0:ℝ) 1) :=
        (continuous_const.sub (continuous_pow 2)).continuousOn
      exact this
    refine KWIntegrability004.integrableOn_Ioo01_of_collar_bound004
      _ δ ρ (48 * C ^ 2) hδ0 hδ1 hρ0 hρ1
      (hcont.div hpc fun h hh => (p096_pos101 hh).ne') ?_ ?_
    · intro h hh; rw [hzero h hh, zero_div]
    · intro h hx
      have hh0 : 0 < h := lt_trans hρ0 hx.1
      have hp0 : 0 < KWPhysK2096.p096 h := p096_pos101 ⟨hh0, hx.2⟩
      have hb1 := hmul h hx
      have hdiv : (∑ i : Fin 24, ((u h i) ^ 2 + (v h i) ^ 2)) / KWPhysK2096.p096 h
          ≤ 48 * C ^ 2 := by
        rw [div_eq_mul_inv]
        have h2 := mul_le_mul_of_nonneg_right hb1 (le_of_lt (inv_pos.mpr hp0))
        rwa [mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one] at h2
      rw [abs_of_nonneg (div_nonneg (hnn h) (le_of_lt hp0))]
      exact hdiv

/-- `mass101` is the literal `Fin 24` square-sum of the actual meridian fields. -/
theorem mass101_expand101 (q : Pair084) (r : ℝ) :
    (mass101 q r) = fun h : ℝ => ∑ i : Fin 24, ((uMer086 q r h i) ^ 2 + (vMer086 q r h i) ^ 2) := by
  funext h
  unfold mass101 KWPotential100.mass100
  rfl

/-- The two lane-C conclusions, obtained in one unpacking of the admission. -/
theorem mass_pair_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (mass101 q r) I101
      ∧ MeasureTheory.IntegrableOn (fun h => mass101 q r h / KWPhysK2096.p096 h) I101 := by
  obtain ⟨-, hcd, hcol, hbnd, -, -, -⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n q hq r hr hn hm
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := hcol
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbnd⟩ := hbnd
  have key := sumSq_integrable101_generic
    (fun h i => uMer086 q r h i) (fun h i => vMer086 q r h i) δ C ρ
    (fun i => (hcd i).1.continuousOn) (fun i => (hcd i).2.continuousOn)
    hδ0 hδ1 hcol hC hρ0 hρ1
    (fun h hh i => ⟨(hbnd h hh i).1, (hbnd h hh i).2.1⟩)
  have heq := mass101_expand101 q r
  have hI : I101 = Set.Ioo (0:ℝ) 1 := rfl
  rw [hI, heq]
  exact key

/-- **Lane C target 1.**  The actual unweighted Euclidean mass is integrable on
`I101`, under the original hypotheses only. -/
theorem mass_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (mass101 q r) I101 :=
  (mass_pair_integrable101 n q hq r hr hn hm).1

/-- **Lane C target 2.**  The `p096`-divided unweighted mass is integrable on
`I101`: the collar bound `|u|, |v| ≤ C * s093` makes the pole cancel. -/
theorem mass_div_p_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (fun h => mass101 q r h / KWPhysK2096.p096 h) I101 :=
  (mass_pair_integrable101 n q hq r hr hn hm).2

/-! ### Convenience exports for the parent join -/

/-- The high-mode margin `((n-2)^2 / p) * mass` is integrable on `I101`. -/
theorem margin_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (margin101 n q r) I101 := by
  have h2 := mass_div_p_integrable101 n q hq r hr hn hm
  have heq : (margin101 n q r)
      = fun h : ℝ => ((n : ℝ) - 2) ^ 2 * (mass101 q r h / KWPhysK2096.p096 h) :=
    funext fun h => margin_eq101 n q r h
  rw [heq]
  exact h2.const_mul _

/-- The mass part of `potential_split101` is integrable on `I101`. -/
theorem massTerm_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn
      (fun h => ((n : ℝ) ^ 2 / KWPhysK2096.p096 h + 2) * mass101 q r h) I101 := by
  have h1 := mass_integrable101 n q hq r hr hn hm
  have h2 := mass_div_p_integrable101 n q hq r hr hn hm
  have heq : (fun h : ℝ => ((n : ℝ) ^ 2 / KWPhysK2096.p096 h + 2) * mass101 q r h)
      = fun h : ℝ => (n : ℝ) ^ 2 * (mass101 q r h / KWPhysK2096.p096 h)
          + 2 * mass101 q r h := by
    funext h; ring
  rw [heq]
  exact (h2.const_mul ((n : ℝ) ^ 2)).add (h1.const_mul (2 : ℝ))

end KWPotentialIntegral101

end

#check @KWPotentialIntegral101.mass_integrable101
#check @KWPotentialIntegral101.mass_div_p_integrable101
#check @KWPotentialIntegral101.margin_integrable101
#check @KWPotentialIntegral101.massTerm_integrable101
#print axioms KWPotentialIntegral101.mass_integrable101
#print axioms KWPotentialIntegral101.mass_div_p_integrable101
#print axioms KWPotentialIntegral101.margin_integrable101
#print axioms KWPotentialIntegral101.massTerm_integrable101
