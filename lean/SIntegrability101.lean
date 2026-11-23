/-
Packet 101, lane B.  Absolute integrability on `Ioo 0 1` of the ACTUAL mixed
coupling sum `sSum101 = ∑ i ∑ j v i * S096 i j * u j`, with the frozen sign and
the frozen `v * S * u` order (no transpose, no zero-coupling assumption).

Suppliers, all accepted: `KWHighJoin093.high_mode_actual_admission093` (the only
profile input), `KWIntegrability004.integrableOn_Ioo01_of_collar_bound004` (the
three-region criterion), `KWSAll098.S096_eq_Stab097098` (actual `S096` = frozen
sparse table on the interior) and `KWCoupB099.S_row_abs_le` (accepted row bound).

No new mathematical premise survives in the final statement.
-/
import IntegralData101
import CoefficientJoin098
import CouplingBounds099

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KWPotentialIntegral101

open Finset KWInteger084 KWData086

/-! ### Continuity of the actual coupling block on the open interior -/

private theorem sqCont101 :
    ContinuousOn (fun h : ℝ => KWPhysK2096.sq096 h) (Set.Ioo (0:ℝ) 1) := by
  have hc : Continuous fun h : ℝ => Real.sqrt (1 - h ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact hc.continuousOn

private theorem sqNe101 : ∀ h ∈ Set.Ioo (0:ℝ) 1, KWPhysK2096.sq096 h ≠ 0 := by
  intro h hh
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hs : (0:ℝ) < KWPhysK2096.sq096 h := by
    show (0:ℝ) < Real.sqrt (1 - h ^ 2)
    exact Real.sqrt_pos.mpr hp
  exact ne_of_gt hs

private theorem sqPow2Ne101 : ∀ h ∈ Set.Ioo (0:ℝ) 1, KWPhysK2096.sq096 h ^ 2 ≠ 0 :=
  fun h hh => pow_ne_zero _ (sqNe101 h hh)

private theorem sqPow3Ne101 : ∀ h ∈ Set.Ioo (0:ℝ) 1, KWPhysK2096.sq096 h ^ 3 ≠ 0 :=
  fun h hh => pow_ne_zero _ (sqNe101 h hh)

private theorem idCont101 : ContinuousOn (fun h : ℝ => h) (Set.Ioo (0:ℝ) 1) :=
  continuous_id.continuousOn

/-- Shape 1 of the six S-table shapes. -/
private theorem shA101 :
    ContinuousOn (fun h : ℝ => h ^ 3 / KWPhysK2096.sq096 h ^ 3 + h / KWPhysK2096.sq096 h
      - h / KWPhysK2096.sq096 h ^ 3) (Set.Ioo (0:ℝ) 1) :=
  (((idCont101.pow 3).div (sqCont101.pow 3) sqPow3Ne101).add
      (idCont101.div sqCont101 sqNe101)).sub
    (idCont101.div (sqCont101.pow 3) sqPow3Ne101)

/-- Shape 2: the negative of shape 1. -/
private theorem shB101 :
    ContinuousOn (fun h : ℝ => -h ^ 3 / KWPhysK2096.sq096 h ^ 3 - h / KWPhysK2096.sq096 h
      + h / KWPhysK2096.sq096 h ^ 3) (Set.Ioo (0:ℝ) 1) :=
  ((((idCont101.pow 3).neg.div (sqCont101.pow 3) sqPow3Ne101).sub
      (idCont101.div sqCont101 sqNe101)).add
    (idCont101.div (sqCont101.pow 3) sqPow3Ne101))

/-- Shape 5. -/
private theorem shE101 :
    ContinuousOn (fun h : ℝ => (2 : ℝ) / KWPhysK2096.sq096 h ^ 2) (Set.Ioo (0:ℝ) 1) :=
  continuousOn_const.div (sqCont101.pow 2) sqPow2Ne101

/-- Shape 6. -/
private theorem shF101 :
    ContinuousOn (fun h : ℝ => -(2 : ℝ) / KWPhysK2096.sq096 h ^ 2) (Set.Ioo (0:ℝ) 1) :=
  continuousOn_const.div (sqCont101.pow 2) sqPow2Ne101

/-- Every entry of the frozen sparse `S` table is continuous on the interior. -/
private theorem stabCont101 (i j : Fin 24) :
    ContinuousOn
      (fun h : ℝ => KWSparse097.Stab097N i.val j.val h (KWPhysK2096.sq096 h))
      (Set.Ioo (0:ℝ) 1) := by
  fin_cases i <;> fin_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shF101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shF101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shF101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shE101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shE101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shE101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shF101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shF101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shF101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shB101
  · exact shE101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shE101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shE101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact shA101
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const

/-- The ACTUAL coupling block is continuous on the open interior. -/
private theorem sCont101 (i j : Fin 24) :
    ContinuousOn (fun h : ℝ => KWPhysK2096.S096 h i j) (Set.Ioo (0:ℝ) 1) := by
  refine (stabCont101 i j).congr ?_
  intro h hh
  exact KWSAll098.S096_eq_Stab097098 hh.1 hh.2 i j

/-! ### The three clauses of the accepted collar criterion -/

/-- Continuity clause. -/
private theorem sSumCont101 (q : Pair084) (r : ℝ)
    (hu : ∀ k : Fin 24, ContinuousOn (fun h : ℝ => uMer086 q r h k) (Set.Ioo (0:ℝ) 1))
    (hv : ∀ k : Fin 24, ContinuousOn (fun h : ℝ => vMer086 q r h k) (Set.Ioo (0:ℝ) 1)) :
    ContinuousOn (sSum101 q r) (Set.Ioo (0:ℝ) 1) := by
  show ContinuousOn (fun h : ℝ => ∑ i : Fin 24, ∑ j : Fin 24,
    vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j) (Set.Ioo (0:ℝ) 1)
  refine continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ => ?_))
  exact ((hv i).mul (sCont101 i j)).mul (hu j)

/-- Collar-vanishing clause: one vanishing family already kills every term. -/
private theorem sSumZero101 (q : Pair084) (r h : ℝ)
    (hz : ∀ k : Fin 24, uMer086 q r h k = 0) : sSum101 q r h = 0 := by
  show (∑ i : Fin 24, ∑ j : Fin 24,
    vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j) = 0
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  rw [hz j]
  ring

/-- Pole-boundedness clause, from the `O(s)` value bounds and the accepted
099 absolute row bound `∑ j |S| ≤ 2 + 2/p`. -/
private theorem sSumBound101 (q : Pair084) (r C h : ℝ) (hC : 0 ≤ C)
    (hh0 : 0 < h) (hh1 : h < 1)
    (hu : ∀ k : Fin 24, |uMer086 q r h k| ≤ C * KWHigh093.s093 h)
    (hv : ∀ k : Fin 24, |vMer086 q r h k| ≤ C * KWHigh093.s093 h) :
    |sSum101 q r h| ≤ 96 * C ^ 2 := by
  have hpp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hp1 : (1 - h ^ 2) ≤ 1 := by nlinarith
  have hsnn : (0:ℝ) ≤ KWHigh093.s093 h := Real.sqrt_nonneg _
  have hsq : KWHigh093.s093 h * KWHigh093.s093 h = 1 - h ^ 2 := by
    show Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) = 1 - h ^ 2
    exact Real.mul_self_sqrt hpp.le
  have hpdef : KWPhysK2096.p096 h = 1 - h ^ 2 := rfl
  have hpne : KWPhysK2096.p096 h ≠ 0 := by rw [hpdef]; exact ne_of_gt hpp
  have hCsq : (0:ℝ) ≤ C ^ 2 * KWPhysK2096.p096 h := by
    rw [hpdef]; exact mul_nonneg (sq_nonneg C) hpp.le
  have hent : ∀ i j : Fin 24,
      |vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j|
        ≤ (C ^ 2 * KWPhysK2096.p096 h) * |KWPhysK2096.S096 h i j| := by
    intro i j
    have hvu : |vMer086 q r h i| * |uMer086 q r h j| ≤ C ^ 2 * KWPhysK2096.p096 h := by
      calc |vMer086 q r h i| * |uMer086 q r h j|
          ≤ (C * KWHigh093.s093 h) * (C * KWHigh093.s093 h) :=
            mul_le_mul (hv i) (hu j) (abs_nonneg _) (mul_nonneg hC hsnn)
        _ = C ^ 2 * KWPhysK2096.p096 h := by rw [hpdef, ← hsq]; ring
    have habs : |vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j|
        = |vMer086 q r h i| * |uMer086 q r h j| * |KWPhysK2096.S096 h i j| := by
      rw [abs_mul, abs_mul]; ring
    rw [habs]
    exact mul_le_mul_of_nonneg_right hvu (abs_nonneg _)
  have h2p : KWPhysK2096.p096 h * (2 / KWPhysK2096.p096 h) = 2 := by field_simp
  have hkey : KWPhysK2096.p096 h * (2 + 2 / KWPhysK2096.p096 h)
      = 2 * KWPhysK2096.p096 h + 2 := by rw [mul_add, h2p]; ring
  show |∑ i : Fin 24, ∑ j : Fin 24,
    vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j| ≤ 96 * C ^ 2
  calc |∑ i : Fin 24, ∑ j : Fin 24,
          vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j|
      ≤ ∑ i : Fin 24, |∑ j : Fin 24,
          vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 24, ∑ j : Fin 24,
          |vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 24, (C ^ 2 * KWPhysK2096.p096 h) * (2 + 2 / KWPhysK2096.p096 h) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc ∑ j : Fin 24, |vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j|
            ≤ ∑ j : Fin 24, (C ^ 2 * KWPhysK2096.p096 h) * |KWPhysK2096.S096 h i j| :=
              Finset.sum_le_sum (fun j _ => hent i j)
          _ = (C ^ 2 * KWPhysK2096.p096 h) * ∑ j : Fin 24, |KWPhysK2096.S096 h i j| := by
              rw [Finset.mul_sum]
          _ ≤ (C ^ 2 * KWPhysK2096.p096 h) * (2 + 2 / KWPhysK2096.p096 h) :=
              mul_le_mul_of_nonneg_left (KWCoupB099.S_row_abs_le hh0 hh1 i) hCsq
    _ = 24 * ((C ^ 2 * KWPhysK2096.p096 h) * (2 + 2 / KWPhysK2096.p096 h)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    _ = 24 * C ^ 2 * (2 * KWPhysK2096.p096 h + 2) := by rw [← hkey]; ring
    _ ≤ 96 * C ^ 2 := by
        rw [hpdef]
        nlinarith [sq_nonneg C, hpp, hp1]

/-! ### Lane B target -/

set_option maxHeartbeats 2000000 in
/-- **Lane B target.**  The actual mixed coupling sum is absolutely integrable
on the open interior height interval, with no surviving extra premise. -/
theorem sSum_integrable101 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (sSum101 q r) I101 := by
  obtain ⟨-, hcd, hcol, hbnd, -, -, -⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n q hq r hr hn hm
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := hcol
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbnd⟩ := hbnd
  exact KWIntegrability004.integrableOn_Ioo01_of_collar_bound004
    (sSum101 q r) δ ρ (96 * C ^ 2) hδ0 hδ1 hρ0 hρ1
    (sSumCont101 q r (fun k => (hcd k).1.continuousOn) (fun k => (hcd k).2.continuousOn))
    (fun h hh => sSumZero101 q r h (fun k => (hcol h hh k).1))
    (fun h hx => sSumBound101 q r C h hC (lt_trans hρ0 hx.1) hx.2
      (fun k => (hbnd h hx k).1) (fun k => (hbnd h hx k).2.1))

end KWPotentialIntegral101
