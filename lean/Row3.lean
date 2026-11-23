import MTheta307

/-!
# Job 335 (ENERGY-STEPC3-HENT-Lean, repair 2): output row 3 of the gauged multiplier, entry by entry

For every basis input `E (s,l,m)` and Lie component `k`: `v_slm_3_k` is the exact value of
`KWWDZ269.Mlin A P 0 P' (E (s,l,m)) 3 k` (0 or a signed single atom `A l k` / `P l k - P' l k`),
`b_slm_3_k` the bound `≤ B` from the two atom families, `row_3` all 72 entries of the row.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWRows335R3

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

theorem v_000_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_000_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_000_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 1 = -A 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = -A 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_000_3_1, abs_neg]
  exact hA 3 2

theorem v_000_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 2 = A 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = A 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_000_3_2]
  exact hA 3 1

theorem v_001_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 0 = A 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = A 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_001_3_0]
  exact hA 3 2

theorem v_001_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_001_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_001_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 2 = -A 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = -A 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_001_3_2, abs_neg]
  exact hA 3 0

theorem v_002_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 0 = -A 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = -A 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_002_3_0, abs_neg]
  exact hA 3 1

theorem v_002_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 1 = A 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = A 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_002_3_1]
  exact hA 3 0

theorem v_002_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_002_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_010_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_010_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_010_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 1 = -(P 2 2 - P' 2 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = -(P 2 2 - P' 2 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_010_3_1, abs_neg]
  exact hP 2 2

theorem v_010_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 2 = P 2 1 - P' 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = P 2 1 - P' 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_010_3_2]
  exact hP 2 1

theorem v_011_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 0 = P 2 2 - P' 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = P 2 2 - P' 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_011_3_0]
  exact hP 2 2

theorem v_011_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_011_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_011_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 2 = -(P 2 0 - P' 2 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = -(P 2 0 - P' 2 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_011_3_2, abs_neg]
  exact hP 2 0

theorem v_012_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 0 = -(P 2 1 - P' 2 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = -(P 2 1 - P' 2 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_012_3_0, abs_neg]
  exact hP 2 1

theorem v_012_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 1 = P 2 0 - P' 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = P 2 0 - P' 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_012_3_1]
  exact hP 2 0

theorem v_012_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_012_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_020_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_020_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_020_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 1 = P 1 2 - P' 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = P 1 2 - P' 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_020_3_1]
  exact hP 1 2

theorem v_020_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 2 = -(P 1 1 - P' 1 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = -(P 1 1 - P' 1 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_020_3_2, abs_neg]
  exact hP 1 1

theorem v_021_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 0 = -(P 1 2 - P' 1 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = -(P 1 2 - P' 1 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_021_3_0, abs_neg]
  exact hP 1 2

theorem v_021_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_021_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_021_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 2 = P 1 0 - P' 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = P 1 0 - P' 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_021_3_2]
  exact hP 1 0

theorem v_022_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 0 = P 1 1 - P' 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = P 1 1 - P' 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_022_3_0]
  exact hP 1 1

theorem v_022_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 1 = -(P 1 0 - P' 1 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = -(P 1 0 - P' 1 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_022_3_1, abs_neg]
  exact hP 1 0

theorem v_022_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_022_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_030_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_030_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_030_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 1 = A 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = A 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_030_3_1]
  exact hA 0 2

theorem v_030_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 2 = -A 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = -A 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_030_3_2, abs_neg]
  exact hA 0 1

theorem v_031_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 0 = -A 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = -A 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_031_3_0, abs_neg]
  exact hA 0 2

theorem v_031_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_031_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_031_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 2 = A 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = A 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_031_3_2]
  exact hA 0 0

theorem v_032_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 0 = A 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = A 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_032_3_0]
  exact hA 0 1

theorem v_032_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 1 = -A 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = -A 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_032_3_1, abs_neg]
  exact hA 0 0

theorem v_032_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_032_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_100_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_100_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_100_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 1 = P 3 2 - P' 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = P 3 2 - P' 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_100_3_1]
  exact hP 3 2

theorem v_100_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 2 = -(P 3 1 - P' 3 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = -(P 3 1 - P' 3 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_100_3_2, abs_neg]
  exact hP 3 1

theorem v_101_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 0 = -(P 3 2 - P' 3 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = -(P 3 2 - P' 3 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_101_3_0, abs_neg]
  exact hP 3 2

theorem v_101_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_101_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_101_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 2 = P 3 0 - P' 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = P 3 0 - P' 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_101_3_2]
  exact hP 3 0

theorem v_102_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 0 = P 3 1 - P' 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = P 3 1 - P' 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_102_3_0]
  exact hP 3 1

theorem v_102_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 1 = -(P 3 0 - P' 3 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = -(P 3 0 - P' 3 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_102_3_1, abs_neg]
  exact hP 3 0

theorem v_102_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_102_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_110_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_110_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_110_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 1 = -A 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = -A 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_110_3_1, abs_neg]
  exact hA 2 2

theorem v_110_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 2 = A 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = A 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_110_3_2]
  exact hA 2 1

theorem v_111_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 0 = A 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = A 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_111_3_0]
  exact hA 2 2

theorem v_111_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_111_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_111_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 2 = -A 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = -A 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_111_3_2, abs_neg]
  exact hA 2 0

theorem v_112_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 0 = -A 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = -A 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_112_3_0, abs_neg]
  exact hA 2 1

theorem v_112_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 1 = A 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = A 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_112_3_1]
  exact hA 2 0

theorem v_112_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_112_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_120_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_120_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_120_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 1 = A 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = A 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_120_3_1]
  exact hA 1 2

theorem v_120_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 2 = -A 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = -A 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_120_3_2, abs_neg]
  exact hA 1 1

theorem v_121_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 0 = -A 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = -A 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_121_3_0, abs_neg]
  exact hA 1 2

theorem v_121_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_121_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_121_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 2 = A 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = A 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_121_3_2]
  exact hA 1 0

theorem v_122_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 0 = A 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = A 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_122_3_0]
  exact hA 1 1

theorem v_122_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 1 = -A 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = -A 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_122_3_1, abs_neg]
  exact hA 1 0

theorem v_122_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_122_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_130_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 3 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 0| ≤ B := by
  rw [v_130_3_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_130_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 1 = -(P 0 2 - P' 0 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 3 1 = -(P 0 2 - P' 0 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 1| ≤ B := by
  rw [v_130_3_1, abs_neg]
  exact hP 0 2

theorem v_130_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 2 = P 0 1 - P' 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 3 2 = P 0 1 - P' 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 3 2| ≤ B := by
  rw [v_130_3_2]
  exact hP 0 1

theorem v_131_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 0 = P 0 2 - P' 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 3 0 = P 0 2 - P' 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 0| ≤ B := by
  rw [v_131_3_0]
  exact hP 0 2

theorem v_131_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 3 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 1| ≤ B := by
  rw [v_131_3_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_131_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 2 = -(P 0 0 - P' 0 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 3 2 = -(P 0 0 - P' 0 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 3 2| ≤ B := by
  rw [v_131_3_2, abs_neg]
  exact hP 0 0

theorem v_132_3_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 0 = -(P 0 1 - P' 0 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 3 0 = -(P 0 1 - P' 0 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_3_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 0| ≤ B := by
  rw [v_132_3_0, abs_neg]
  exact hP 0 1

theorem v_132_3_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 1 = P 0 0 - P' 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 3 1 = P 0 0 - P' 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_3_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 1| ≤ B := by
  rw [v_132_3_1]
  exact hP 0 0

theorem v_132_3_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 3 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_3_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 3 2| ≤ B := by
  rw [v_132_3_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

/-- All 72 entries of output row 3: `|Mlin A P 0 P' (E p) 3 k| ≤ B` from the two atom families. -/
theorem row_3 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B)
    (p : Fin 2 × Fin 4 × Fin 3) (k : Fin 3) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E p) 3 k| ≤ B := by
  obtain ⟨s, l, m⟩ := p
  fin_cases s <;> fin_cases l <;> fin_cases m <;> fin_cases k
  · first | exact b_000_3_0 A P P' B hA hP | simpa using b_000_3_0 A P P' B hA hP
  · first | exact b_000_3_1 A P P' B hA hP | simpa using b_000_3_1 A P P' B hA hP
  · first | exact b_000_3_2 A P P' B hA hP | simpa using b_000_3_2 A P P' B hA hP
  · first | exact b_001_3_0 A P P' B hA hP | simpa using b_001_3_0 A P P' B hA hP
  · first | exact b_001_3_1 A P P' B hA hP | simpa using b_001_3_1 A P P' B hA hP
  · first | exact b_001_3_2 A P P' B hA hP | simpa using b_001_3_2 A P P' B hA hP
  · first | exact b_002_3_0 A P P' B hA hP | simpa using b_002_3_0 A P P' B hA hP
  · first | exact b_002_3_1 A P P' B hA hP | simpa using b_002_3_1 A P P' B hA hP
  · first | exact b_002_3_2 A P P' B hA hP | simpa using b_002_3_2 A P P' B hA hP
  · first | exact b_010_3_0 A P P' B hA hP | simpa using b_010_3_0 A P P' B hA hP
  · first | exact b_010_3_1 A P P' B hA hP | simpa using b_010_3_1 A P P' B hA hP
  · first | exact b_010_3_2 A P P' B hA hP | simpa using b_010_3_2 A P P' B hA hP
  · first | exact b_011_3_0 A P P' B hA hP | simpa using b_011_3_0 A P P' B hA hP
  · first | exact b_011_3_1 A P P' B hA hP | simpa using b_011_3_1 A P P' B hA hP
  · first | exact b_011_3_2 A P P' B hA hP | simpa using b_011_3_2 A P P' B hA hP
  · first | exact b_012_3_0 A P P' B hA hP | simpa using b_012_3_0 A P P' B hA hP
  · first | exact b_012_3_1 A P P' B hA hP | simpa using b_012_3_1 A P P' B hA hP
  · first | exact b_012_3_2 A P P' B hA hP | simpa using b_012_3_2 A P P' B hA hP
  · first | exact b_020_3_0 A P P' B hA hP | simpa using b_020_3_0 A P P' B hA hP
  · first | exact b_020_3_1 A P P' B hA hP | simpa using b_020_3_1 A P P' B hA hP
  · first | exact b_020_3_2 A P P' B hA hP | simpa using b_020_3_2 A P P' B hA hP
  · first | exact b_021_3_0 A P P' B hA hP | simpa using b_021_3_0 A P P' B hA hP
  · first | exact b_021_3_1 A P P' B hA hP | simpa using b_021_3_1 A P P' B hA hP
  · first | exact b_021_3_2 A P P' B hA hP | simpa using b_021_3_2 A P P' B hA hP
  · first | exact b_022_3_0 A P P' B hA hP | simpa using b_022_3_0 A P P' B hA hP
  · first | exact b_022_3_1 A P P' B hA hP | simpa using b_022_3_1 A P P' B hA hP
  · first | exact b_022_3_2 A P P' B hA hP | simpa using b_022_3_2 A P P' B hA hP
  · first | exact b_030_3_0 A P P' B hA hP | simpa using b_030_3_0 A P P' B hA hP
  · first | exact b_030_3_1 A P P' B hA hP | simpa using b_030_3_1 A P P' B hA hP
  · first | exact b_030_3_2 A P P' B hA hP | simpa using b_030_3_2 A P P' B hA hP
  · first | exact b_031_3_0 A P P' B hA hP | simpa using b_031_3_0 A P P' B hA hP
  · first | exact b_031_3_1 A P P' B hA hP | simpa using b_031_3_1 A P P' B hA hP
  · first | exact b_031_3_2 A P P' B hA hP | simpa using b_031_3_2 A P P' B hA hP
  · first | exact b_032_3_0 A P P' B hA hP | simpa using b_032_3_0 A P P' B hA hP
  · first | exact b_032_3_1 A P P' B hA hP | simpa using b_032_3_1 A P P' B hA hP
  · first | exact b_032_3_2 A P P' B hA hP | simpa using b_032_3_2 A P P' B hA hP
  · first | exact b_100_3_0 A P P' B hA hP | simpa using b_100_3_0 A P P' B hA hP
  · first | exact b_100_3_1 A P P' B hA hP | simpa using b_100_3_1 A P P' B hA hP
  · first | exact b_100_3_2 A P P' B hA hP | simpa using b_100_3_2 A P P' B hA hP
  · first | exact b_101_3_0 A P P' B hA hP | simpa using b_101_3_0 A P P' B hA hP
  · first | exact b_101_3_1 A P P' B hA hP | simpa using b_101_3_1 A P P' B hA hP
  · first | exact b_101_3_2 A P P' B hA hP | simpa using b_101_3_2 A P P' B hA hP
  · first | exact b_102_3_0 A P P' B hA hP | simpa using b_102_3_0 A P P' B hA hP
  · first | exact b_102_3_1 A P P' B hA hP | simpa using b_102_3_1 A P P' B hA hP
  · first | exact b_102_3_2 A P P' B hA hP | simpa using b_102_3_2 A P P' B hA hP
  · first | exact b_110_3_0 A P P' B hA hP | simpa using b_110_3_0 A P P' B hA hP
  · first | exact b_110_3_1 A P P' B hA hP | simpa using b_110_3_1 A P P' B hA hP
  · first | exact b_110_3_2 A P P' B hA hP | simpa using b_110_3_2 A P P' B hA hP
  · first | exact b_111_3_0 A P P' B hA hP | simpa using b_111_3_0 A P P' B hA hP
  · first | exact b_111_3_1 A P P' B hA hP | simpa using b_111_3_1 A P P' B hA hP
  · first | exact b_111_3_2 A P P' B hA hP | simpa using b_111_3_2 A P P' B hA hP
  · first | exact b_112_3_0 A P P' B hA hP | simpa using b_112_3_0 A P P' B hA hP
  · first | exact b_112_3_1 A P P' B hA hP | simpa using b_112_3_1 A P P' B hA hP
  · first | exact b_112_3_2 A P P' B hA hP | simpa using b_112_3_2 A P P' B hA hP
  · first | exact b_120_3_0 A P P' B hA hP | simpa using b_120_3_0 A P P' B hA hP
  · first | exact b_120_3_1 A P P' B hA hP | simpa using b_120_3_1 A P P' B hA hP
  · first | exact b_120_3_2 A P P' B hA hP | simpa using b_120_3_2 A P P' B hA hP
  · first | exact b_121_3_0 A P P' B hA hP | simpa using b_121_3_0 A P P' B hA hP
  · first | exact b_121_3_1 A P P' B hA hP | simpa using b_121_3_1 A P P' B hA hP
  · first | exact b_121_3_2 A P P' B hA hP | simpa using b_121_3_2 A P P' B hA hP
  · first | exact b_122_3_0 A P P' B hA hP | simpa using b_122_3_0 A P P' B hA hP
  · first | exact b_122_3_1 A P P' B hA hP | simpa using b_122_3_1 A P P' B hA hP
  · first | exact b_122_3_2 A P P' B hA hP | simpa using b_122_3_2 A P P' B hA hP
  · first | exact b_130_3_0 A P P' B hA hP | simpa using b_130_3_0 A P P' B hA hP
  · first | exact b_130_3_1 A P P' B hA hP | simpa using b_130_3_1 A P P' B hA hP
  · first | exact b_130_3_2 A P P' B hA hP | simpa using b_130_3_2 A P P' B hA hP
  · first | exact b_131_3_0 A P P' B hA hP | simpa using b_131_3_0 A P P' B hA hP
  · first | exact b_131_3_1 A P P' B hA hP | simpa using b_131_3_1 A P P' B hA hP
  · first | exact b_131_3_2 A P P' B hA hP | simpa using b_131_3_2 A P P' B hA hP
  · first | exact b_132_3_0 A P P' B hA hP | simpa using b_132_3_0 A P P' B hA hP
  · first | exact b_132_3_1 A P P' B hA hP | simpa using b_132_3_1 A P P' B hA hP
  · first | exact b_132_3_2 A P P' B hA hP | simpa using b_132_3_2 A P P' B hA hP

end KWRows335R3
