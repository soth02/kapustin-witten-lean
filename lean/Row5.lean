import MTheta307

/-!
# Job 335 (ENERGY-STEPC3-HENT-Lean, repair 2): output row 5 of the gauged multiplier, entry by entry

For every basis input `E (s,l,m)` and Lie component `k`: `v_slm_5_k` is the exact value of
`KWWDZ269.Mlin A P 0 P' (E (s,l,m)) 5 k` (0 or a signed single atom `A l k` / `P l k - P' l k`),
`b_slm_5_k` the bound `≤ B` from the two atom families, `row_5` all 72 entries of the row.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWRows335R5

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

theorem v_000_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_000_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_000_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 1 = -(P 1 2 - P' 1 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = -(P 1 2 - P' 1 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_000_5_1, abs_neg]
  exact hP 1 2

theorem v_000_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 2 = P 1 1 - P' 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = P 1 1 - P' 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_000_5_2]
  exact hP 1 1

theorem v_001_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 0 = P 1 2 - P' 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = P 1 2 - P' 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_001_5_0]
  exact hP 1 2

theorem v_001_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_001_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_001_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 2 = -(P 1 0 - P' 1 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = -(P 1 0 - P' 1 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_001_5_2, abs_neg]
  exact hP 1 0

theorem v_002_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 0 = -(P 1 1 - P' 1 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = -(P 1 1 - P' 1 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_002_5_0, abs_neg]
  exact hP 1 1

theorem v_002_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 1 = P 1 0 - P' 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = P 1 0 - P' 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_002_5_1]
  exact hP 1 0

theorem v_002_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_002_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_010_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_010_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_010_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 1 = P 0 2 - P' 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = P 0 2 - P' 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_010_5_1]
  exact hP 0 2

theorem v_010_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 2 = -(P 0 1 - P' 0 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = -(P 0 1 - P' 0 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_010_5_2, abs_neg]
  exact hP 0 1

theorem v_011_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 0 = -(P 0 2 - P' 0 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = -(P 0 2 - P' 0 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_011_5_0, abs_neg]
  exact hP 0 2

theorem v_011_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_011_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_011_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 2 = P 0 0 - P' 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = P 0 0 - P' 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_011_5_2]
  exact hP 0 0

theorem v_012_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 0 = P 0 1 - P' 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = P 0 1 - P' 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_012_5_0]
  exact hP 0 1

theorem v_012_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 1 = -(P 0 0 - P' 0 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = -(P 0 0 - P' 0 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_012_5_1, abs_neg]
  exact hP 0 0

theorem v_012_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_012_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_020_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_020_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_020_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 1 = -A 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = -A 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_020_5_1, abs_neg]
  exact hA 3 2

theorem v_020_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 2 = A 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = A 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_020_5_2]
  exact hA 3 1

theorem v_021_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 0 = A 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = A 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_021_5_0]
  exact hA 3 2

theorem v_021_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_021_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_021_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 2 = -A 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = -A 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_021_5_2, abs_neg]
  exact hA 3 0

theorem v_022_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 0 = -A 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = -A 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_022_5_0, abs_neg]
  exact hA 3 1

theorem v_022_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 1 = A 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = A 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_022_5_1]
  exact hA 3 0

theorem v_022_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_022_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_030_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_030_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_030_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 1 = A 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = A 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_030_5_1]
  exact hA 2 2

theorem v_030_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 2 = -A 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = -A 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_030_5_2, abs_neg]
  exact hA 2 1

theorem v_031_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 0 = -A 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = -A 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_031_5_0, abs_neg]
  exact hA 2 2

theorem v_031_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_031_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_031_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 2 = A 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = A 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_031_5_2]
  exact hA 2 0

theorem v_032_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 0 = A 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = A 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_032_5_0]
  exact hA 2 1

theorem v_032_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 1 = -A 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = -A 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_032_5_1, abs_neg]
  exact hA 2 0

theorem v_032_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_032_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_100_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_100_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_100_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 1 = -A 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = -A 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_100_5_1, abs_neg]
  exact hA 1 2

theorem v_100_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 2 = A 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = A 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_100_5_2]
  exact hA 1 1

theorem v_101_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 0 = A 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = A 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_101_5_0]
  exact hA 1 2

theorem v_101_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_101_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_101_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 2 = -A 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = -A 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_101_5_2, abs_neg]
  exact hA 1 0

theorem v_102_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 0 = -A 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = -A 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_102_5_0, abs_neg]
  exact hA 1 1

theorem v_102_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 1 = A 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = A 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_102_5_1]
  exact hA 1 0

theorem v_102_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_102_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_110_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_110_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_110_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 1 = A 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = A 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_110_5_1]
  exact hA 0 2

theorem v_110_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 2 = -A 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = -A 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_110_5_2, abs_neg]
  exact hA 0 1

theorem v_111_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 0 = -A 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = -A 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_111_5_0, abs_neg]
  exact hA 0 2

theorem v_111_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_111_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_111_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 2 = A 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = A 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_111_5_2]
  exact hA 0 0

theorem v_112_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 0 = A 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = A 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_112_5_0]
  exact hA 0 1

theorem v_112_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 1 = -A 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = -A 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_112_5_1, abs_neg]
  exact hA 0 0

theorem v_112_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_112_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_120_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_120_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_120_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 1 = P 3 2 - P' 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = P 3 2 - P' 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_120_5_1]
  exact hP 3 2

theorem v_120_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 2 = -(P 3 1 - P' 3 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = -(P 3 1 - P' 3 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_120_5_2, abs_neg]
  exact hP 3 1

theorem v_121_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 0 = -(P 3 2 - P' 3 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = -(P 3 2 - P' 3 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_121_5_0, abs_neg]
  exact hP 3 2

theorem v_121_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_121_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_121_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 2 = P 3 0 - P' 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = P 3 0 - P' 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_121_5_2]
  exact hP 3 0

theorem v_122_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 0 = P 3 1 - P' 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = P 3 1 - P' 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_122_5_0]
  exact hP 3 1

theorem v_122_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 1 = -(P 3 0 - P' 3 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = -(P 3 0 - P' 3 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_122_5_1, abs_neg]
  exact hP 3 0

theorem v_122_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_122_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_130_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 5 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 0| ≤ B := by
  rw [v_130_5_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_130_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 1 = -(P 2 2 - P' 2 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 5 1 = -(P 2 2 - P' 2 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 1| ≤ B := by
  rw [v_130_5_1, abs_neg]
  exact hP 2 2

theorem v_130_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 2 = P 2 1 - P' 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 5 2 = P 2 1 - P' 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 5 2| ≤ B := by
  rw [v_130_5_2]
  exact hP 2 1

theorem v_131_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 0 = P 2 2 - P' 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 5 0 = P 2 2 - P' 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 0| ≤ B := by
  rw [v_131_5_0]
  exact hP 2 2

theorem v_131_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 5 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 1| ≤ B := by
  rw [v_131_5_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_131_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 2 = -(P 2 0 - P' 2 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 5 2 = -(P 2 0 - P' 2 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 5 2| ≤ B := by
  rw [v_131_5_2, abs_neg]
  exact hP 2 0

theorem v_132_5_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 0 = -(P 2 1 - P' 2 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 5 0 = -(P 2 1 - P' 2 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_5_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 0| ≤ B := by
  rw [v_132_5_0, abs_neg]
  exact hP 2 1

theorem v_132_5_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 1 = P 2 0 - P' 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 5 1 = P 2 0 - P' 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_5_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 1| ≤ B := by
  rw [v_132_5_1]
  exact hP 2 0

theorem v_132_5_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 5 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_5_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 5 2| ≤ B := by
  rw [v_132_5_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

/-- All 72 entries of output row 5: `|Mlin A P 0 P' (E p) 5 k| ≤ B` from the two atom families. -/
theorem row_5 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B)
    (p : Fin 2 × Fin 4 × Fin 3) (k : Fin 3) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E p) 5 k| ≤ B := by
  obtain ⟨s, l, m⟩ := p
  fin_cases s <;> fin_cases l <;> fin_cases m <;> fin_cases k
  · first | exact b_000_5_0 A P P' B hA hP | simpa using b_000_5_0 A P P' B hA hP
  · first | exact b_000_5_1 A P P' B hA hP | simpa using b_000_5_1 A P P' B hA hP
  · first | exact b_000_5_2 A P P' B hA hP | simpa using b_000_5_2 A P P' B hA hP
  · first | exact b_001_5_0 A P P' B hA hP | simpa using b_001_5_0 A P P' B hA hP
  · first | exact b_001_5_1 A P P' B hA hP | simpa using b_001_5_1 A P P' B hA hP
  · first | exact b_001_5_2 A P P' B hA hP | simpa using b_001_5_2 A P P' B hA hP
  · first | exact b_002_5_0 A P P' B hA hP | simpa using b_002_5_0 A P P' B hA hP
  · first | exact b_002_5_1 A P P' B hA hP | simpa using b_002_5_1 A P P' B hA hP
  · first | exact b_002_5_2 A P P' B hA hP | simpa using b_002_5_2 A P P' B hA hP
  · first | exact b_010_5_0 A P P' B hA hP | simpa using b_010_5_0 A P P' B hA hP
  · first | exact b_010_5_1 A P P' B hA hP | simpa using b_010_5_1 A P P' B hA hP
  · first | exact b_010_5_2 A P P' B hA hP | simpa using b_010_5_2 A P P' B hA hP
  · first | exact b_011_5_0 A P P' B hA hP | simpa using b_011_5_0 A P P' B hA hP
  · first | exact b_011_5_1 A P P' B hA hP | simpa using b_011_5_1 A P P' B hA hP
  · first | exact b_011_5_2 A P P' B hA hP | simpa using b_011_5_2 A P P' B hA hP
  · first | exact b_012_5_0 A P P' B hA hP | simpa using b_012_5_0 A P P' B hA hP
  · first | exact b_012_5_1 A P P' B hA hP | simpa using b_012_5_1 A P P' B hA hP
  · first | exact b_012_5_2 A P P' B hA hP | simpa using b_012_5_2 A P P' B hA hP
  · first | exact b_020_5_0 A P P' B hA hP | simpa using b_020_5_0 A P P' B hA hP
  · first | exact b_020_5_1 A P P' B hA hP | simpa using b_020_5_1 A P P' B hA hP
  · first | exact b_020_5_2 A P P' B hA hP | simpa using b_020_5_2 A P P' B hA hP
  · first | exact b_021_5_0 A P P' B hA hP | simpa using b_021_5_0 A P P' B hA hP
  · first | exact b_021_5_1 A P P' B hA hP | simpa using b_021_5_1 A P P' B hA hP
  · first | exact b_021_5_2 A P P' B hA hP | simpa using b_021_5_2 A P P' B hA hP
  · first | exact b_022_5_0 A P P' B hA hP | simpa using b_022_5_0 A P P' B hA hP
  · first | exact b_022_5_1 A P P' B hA hP | simpa using b_022_5_1 A P P' B hA hP
  · first | exact b_022_5_2 A P P' B hA hP | simpa using b_022_5_2 A P P' B hA hP
  · first | exact b_030_5_0 A P P' B hA hP | simpa using b_030_5_0 A P P' B hA hP
  · first | exact b_030_5_1 A P P' B hA hP | simpa using b_030_5_1 A P P' B hA hP
  · first | exact b_030_5_2 A P P' B hA hP | simpa using b_030_5_2 A P P' B hA hP
  · first | exact b_031_5_0 A P P' B hA hP | simpa using b_031_5_0 A P P' B hA hP
  · first | exact b_031_5_1 A P P' B hA hP | simpa using b_031_5_1 A P P' B hA hP
  · first | exact b_031_5_2 A P P' B hA hP | simpa using b_031_5_2 A P P' B hA hP
  · first | exact b_032_5_0 A P P' B hA hP | simpa using b_032_5_0 A P P' B hA hP
  · first | exact b_032_5_1 A P P' B hA hP | simpa using b_032_5_1 A P P' B hA hP
  · first | exact b_032_5_2 A P P' B hA hP | simpa using b_032_5_2 A P P' B hA hP
  · first | exact b_100_5_0 A P P' B hA hP | simpa using b_100_5_0 A P P' B hA hP
  · first | exact b_100_5_1 A P P' B hA hP | simpa using b_100_5_1 A P P' B hA hP
  · first | exact b_100_5_2 A P P' B hA hP | simpa using b_100_5_2 A P P' B hA hP
  · first | exact b_101_5_0 A P P' B hA hP | simpa using b_101_5_0 A P P' B hA hP
  · first | exact b_101_5_1 A P P' B hA hP | simpa using b_101_5_1 A P P' B hA hP
  · first | exact b_101_5_2 A P P' B hA hP | simpa using b_101_5_2 A P P' B hA hP
  · first | exact b_102_5_0 A P P' B hA hP | simpa using b_102_5_0 A P P' B hA hP
  · first | exact b_102_5_1 A P P' B hA hP | simpa using b_102_5_1 A P P' B hA hP
  · first | exact b_102_5_2 A P P' B hA hP | simpa using b_102_5_2 A P P' B hA hP
  · first | exact b_110_5_0 A P P' B hA hP | simpa using b_110_5_0 A P P' B hA hP
  · first | exact b_110_5_1 A P P' B hA hP | simpa using b_110_5_1 A P P' B hA hP
  · first | exact b_110_5_2 A P P' B hA hP | simpa using b_110_5_2 A P P' B hA hP
  · first | exact b_111_5_0 A P P' B hA hP | simpa using b_111_5_0 A P P' B hA hP
  · first | exact b_111_5_1 A P P' B hA hP | simpa using b_111_5_1 A P P' B hA hP
  · first | exact b_111_5_2 A P P' B hA hP | simpa using b_111_5_2 A P P' B hA hP
  · first | exact b_112_5_0 A P P' B hA hP | simpa using b_112_5_0 A P P' B hA hP
  · first | exact b_112_5_1 A P P' B hA hP | simpa using b_112_5_1 A P P' B hA hP
  · first | exact b_112_5_2 A P P' B hA hP | simpa using b_112_5_2 A P P' B hA hP
  · first | exact b_120_5_0 A P P' B hA hP | simpa using b_120_5_0 A P P' B hA hP
  · first | exact b_120_5_1 A P P' B hA hP | simpa using b_120_5_1 A P P' B hA hP
  · first | exact b_120_5_2 A P P' B hA hP | simpa using b_120_5_2 A P P' B hA hP
  · first | exact b_121_5_0 A P P' B hA hP | simpa using b_121_5_0 A P P' B hA hP
  · first | exact b_121_5_1 A P P' B hA hP | simpa using b_121_5_1 A P P' B hA hP
  · first | exact b_121_5_2 A P P' B hA hP | simpa using b_121_5_2 A P P' B hA hP
  · first | exact b_122_5_0 A P P' B hA hP | simpa using b_122_5_0 A P P' B hA hP
  · first | exact b_122_5_1 A P P' B hA hP | simpa using b_122_5_1 A P P' B hA hP
  · first | exact b_122_5_2 A P P' B hA hP | simpa using b_122_5_2 A P P' B hA hP
  · first | exact b_130_5_0 A P P' B hA hP | simpa using b_130_5_0 A P P' B hA hP
  · first | exact b_130_5_1 A P P' B hA hP | simpa using b_130_5_1 A P P' B hA hP
  · first | exact b_130_5_2 A P P' B hA hP | simpa using b_130_5_2 A P P' B hA hP
  · first | exact b_131_5_0 A P P' B hA hP | simpa using b_131_5_0 A P P' B hA hP
  · first | exact b_131_5_1 A P P' B hA hP | simpa using b_131_5_1 A P P' B hA hP
  · first | exact b_131_5_2 A P P' B hA hP | simpa using b_131_5_2 A P P' B hA hP
  · first | exact b_132_5_0 A P P' B hA hP | simpa using b_132_5_0 A P P' B hA hP
  · first | exact b_132_5_1 A P P' B hA hP | simpa using b_132_5_1 A P P' B hA hP
  · first | exact b_132_5_2 A P P' B hA hP | simpa using b_132_5_2 A P P' B hA hP

end KWRows335R5
