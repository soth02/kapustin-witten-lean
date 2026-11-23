import MTheta307

/-!
# Job 335 (ENERGY-STEPC3-HENT-Lean, repair 2): output row 4 of the gauged multiplier, entry by entry

For every basis input `E (s,l,m)` and Lie component `k`: `v_slm_4_k` is the exact value of
`KWWDZ269.Mlin A P 0 P' (E (s,l,m)) 4 k` (0 or a signed single atom `A l k` / `P l k - P' l k`),
`b_slm_4_k` the bound `≤ B` from the two atom families, `row_4` all 72 entries of the row.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWRows335R4

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

theorem v_000_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_000_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_000_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 1 = -(P 0 2 - P' 0 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = -(P 0 2 - P' 0 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_000_4_1, abs_neg]
  exact hP 0 2

theorem v_000_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 2 = P 0 1 - P' 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = P 0 1 - P' 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_000_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_000_4_2]
  exact hP 0 1

theorem v_001_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 0 = P 0 2 - P' 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = P 0 2 - P' 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_001_4_0]
  exact hP 0 2

theorem v_001_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_001_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_001_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 2 = -(P 0 0 - P' 0 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = -(P 0 0 - P' 0 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_001_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_001_4_2, abs_neg]
  exact hP 0 0

theorem v_002_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 0 = -(P 0 1 - P' 0 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = -(P 0 1 - P' 0 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_002_4_0, abs_neg]
  exact hP 0 1

theorem v_002_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 1 = P 0 0 - P' 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = P 0 0 - P' 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_002_4_1]
  exact hP 0 0

theorem v_002_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_002_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_002_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_010_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_010_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_010_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 1 = -(P 1 2 - P' 1 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = -(P 1 2 - P' 1 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_010_4_1, abs_neg]
  exact hP 1 2

theorem v_010_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 2 = P 1 1 - P' 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = P 1 1 - P' 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_010_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_010_4_2]
  exact hP 1 1

theorem v_011_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 0 = P 1 2 - P' 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = P 1 2 - P' 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_011_4_0]
  exact hP 1 2

theorem v_011_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_011_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_011_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 2 = -(P 1 0 - P' 1 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = -(P 1 0 - P' 1 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_011_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_011_4_2, abs_neg]
  exact hP 1 0

theorem v_012_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 0 = -(P 1 1 - P' 1 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = -(P 1 1 - P' 1 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_012_4_0, abs_neg]
  exact hP 1 1

theorem v_012_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 1 = P 1 0 - P' 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = P 1 0 - P' 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_012_4_1]
  exact hP 1 0

theorem v_012_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_012_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_012_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_020_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_020_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_020_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 1 = -(P 2 2 - P' 2 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = -(P 2 2 - P' 2 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_020_4_1, abs_neg]
  exact hP 2 2

theorem v_020_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 2 = P 2 1 - P' 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = P 2 1 - P' 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_020_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_020_4_2]
  exact hP 2 1

theorem v_021_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 0 = P 2 2 - P' 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = P 2 2 - P' 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_021_4_0]
  exact hP 2 2

theorem v_021_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_021_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_021_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 2 = -(P 2 0 - P' 2 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = -(P 2 0 - P' 2 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_021_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_021_4_2, abs_neg]
  exact hP 2 0

theorem v_022_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 0 = -(P 2 1 - P' 2 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = -(P 2 1 - P' 2 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_022_4_0, abs_neg]
  exact hP 2 1

theorem v_022_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 1 = P 2 0 - P' 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = P 2 0 - P' 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_022_4_1]
  exact hP 2 0

theorem v_022_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_022_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_022_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_030_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_030_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_030_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 1 = -(P 3 2 - P' 3 2) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = -(P 3 2 - P' 3 2)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_030_4_1, abs_neg]
  exact hP 3 2

theorem v_030_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 2 = P 3 1 - P' 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = P 3 1 - P' 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_030_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_030_4_2]
  exact hP 3 1

theorem v_031_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 0 = P 3 2 - P' 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = P 3 2 - P' 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_031_4_0]
  exact hP 3 2

theorem v_031_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_031_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_031_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 2 = -(P 3 0 - P' 3 0) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = -(P 3 0 - P' 3 0)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_031_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_031_4_2, abs_neg]
  exact hP 3 0

theorem v_032_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 0 = -(P 3 1 - P' 3 1) := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = -(P 3 1 - P' 3 1)
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_032_4_0, abs_neg]
  exact hP 3 1

theorem v_032_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 1 = P 3 0 - P' 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = P 3 0 - P' 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_032_4_1]
  exact hP 3 0

theorem v_032_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_032_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((0 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_032_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_100_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_100_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_100_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 1 = A 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = A 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_100_4_1]
  exact hA 0 2

theorem v_100_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 2 = -A 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = -A 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_100_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_100_4_2, abs_neg]
  exact hA 0 1

theorem v_101_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 0 = -A 0 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = -A 0 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_101_4_0, abs_neg]
  exact hA 0 2

theorem v_101_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_101_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_101_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 2 = A 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = A 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_101_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_101_4_2]
  exact hA 0 0

theorem v_102_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 0 = A 0 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = A 0 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_102_4_0]
  exact hA 0 1

theorem v_102_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 1 = -A 0 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = -A 0 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_102_4_1, abs_neg]
  exact hA 0 0

theorem v_102_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_102_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (0 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_102_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_110_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_110_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_110_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 1 = A 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = A 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_110_4_1]
  exact hA 1 2

theorem v_110_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 2 = -A 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = -A 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_110_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_110_4_2, abs_neg]
  exact hA 1 1

theorem v_111_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 0 = -A 1 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = -A 1 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_111_4_0, abs_neg]
  exact hA 1 2

theorem v_111_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_111_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_111_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 2 = A 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = A 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_111_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_111_4_2]
  exact hA 1 0

theorem v_112_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 0 = A 1 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = A 1 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_112_4_0]
  exact hA 1 1

theorem v_112_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 1 = -A 1 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = -A 1 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_112_4_1, abs_neg]
  exact hA 1 0

theorem v_112_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_112_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (1 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_112_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_120_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_120_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_120_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 1 = A 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = A 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_120_4_1]
  exact hA 2 2

theorem v_120_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 2 = -A 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = -A 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_120_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_120_4_2, abs_neg]
  exact hA 2 1

theorem v_121_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 0 = -A 2 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = -A 2 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_121_4_0, abs_neg]
  exact hA 2 2

theorem v_121_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_121_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_121_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 2 = A 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = A 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_121_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_121_4_2]
  exact hA 2 0

theorem v_122_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 0 = A 2 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = A 2 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_122_4_0]
  exact hA 2 1

theorem v_122_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 1 = -A 2 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = -A 2 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_122_4_1, abs_neg]
  exact hA 2 0

theorem v_122_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_122_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (2 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_122_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_130_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 0 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 4 0 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 0| ≤ B := by
  rw [v_130_4_0, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_130_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 1 = A 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 4 1 = A 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 1| ≤ B := by
  rw [v_130_4_1]
  exact hA 3 2

theorem v_130_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 2 = -A 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))).2 0 0) 4 2 = -A 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_130_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (0 : Fin 3))) 4 2| ≤ B := by
  rw [v_130_4_2, abs_neg]
  exact hA 3 1

theorem v_131_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 0 = -A 3 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 4 0 = -A 3 2
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 0| ≤ B := by
  rw [v_131_4_0, abs_neg]
  exact hA 3 2

theorem v_131_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 1 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 4 1 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 1| ≤ B := by
  rw [v_131_4_1, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

theorem v_131_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 2 = A 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))).2 0 0) 4 2 = A 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_131_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (1 : Fin 3))) 4 2| ≤ B := by
  rw [v_131_4_2]
  exact hA 3 0

theorem v_132_4_0 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 0 = A 3 1 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 4 0 = A 3 1
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_4_0 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 0| ≤ B := by
  rw [v_132_4_0]
  exact hA 3 1

theorem v_132_4_1 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 1 = -A 3 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 4 1 = -A 3 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_4_1 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 1| ≤ B := by
  rw [v_132_4_1, abs_neg]
  exact hA 3 0

theorem v_132_4_2 (A P P' : Fields) :
    KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 2 = 0 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows A P (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0 -
      KWPrincipalSymbol.orderedRows 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).1 (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))).2 0 0) 4 2 = 0
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWMTheta307.E, KWPrincipalSymbol.orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov,
      bracket, hodge, Pi.single_apply]
  try ring

theorem b_132_4_2 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E ((1 : Fin 2), (3 : Fin 4), (2 : Fin 3))) 4 2| ≤ B := by
  rw [v_132_4_2, abs_zero]
  exact le_trans (abs_nonneg _) (hA 0 0)

/-- All 72 entries of output row 4: `|Mlin A P 0 P' (E p) 4 k| ≤ B` from the two atom families. -/
theorem row_4 (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B)
    (p : Fin 2 × Fin 4 × Fin 3) (k : Fin 3) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E p) 4 k| ≤ B := by
  obtain ⟨s, l, m⟩ := p
  fin_cases s <;> fin_cases l <;> fin_cases m <;> fin_cases k
  · first | exact b_000_4_0 A P P' B hA hP | simpa using b_000_4_0 A P P' B hA hP
  · first | exact b_000_4_1 A P P' B hA hP | simpa using b_000_4_1 A P P' B hA hP
  · first | exact b_000_4_2 A P P' B hA hP | simpa using b_000_4_2 A P P' B hA hP
  · first | exact b_001_4_0 A P P' B hA hP | simpa using b_001_4_0 A P P' B hA hP
  · first | exact b_001_4_1 A P P' B hA hP | simpa using b_001_4_1 A P P' B hA hP
  · first | exact b_001_4_2 A P P' B hA hP | simpa using b_001_4_2 A P P' B hA hP
  · first | exact b_002_4_0 A P P' B hA hP | simpa using b_002_4_0 A P P' B hA hP
  · first | exact b_002_4_1 A P P' B hA hP | simpa using b_002_4_1 A P P' B hA hP
  · first | exact b_002_4_2 A P P' B hA hP | simpa using b_002_4_2 A P P' B hA hP
  · first | exact b_010_4_0 A P P' B hA hP | simpa using b_010_4_0 A P P' B hA hP
  · first | exact b_010_4_1 A P P' B hA hP | simpa using b_010_4_1 A P P' B hA hP
  · first | exact b_010_4_2 A P P' B hA hP | simpa using b_010_4_2 A P P' B hA hP
  · first | exact b_011_4_0 A P P' B hA hP | simpa using b_011_4_0 A P P' B hA hP
  · first | exact b_011_4_1 A P P' B hA hP | simpa using b_011_4_1 A P P' B hA hP
  · first | exact b_011_4_2 A P P' B hA hP | simpa using b_011_4_2 A P P' B hA hP
  · first | exact b_012_4_0 A P P' B hA hP | simpa using b_012_4_0 A P P' B hA hP
  · first | exact b_012_4_1 A P P' B hA hP | simpa using b_012_4_1 A P P' B hA hP
  · first | exact b_012_4_2 A P P' B hA hP | simpa using b_012_4_2 A P P' B hA hP
  · first | exact b_020_4_0 A P P' B hA hP | simpa using b_020_4_0 A P P' B hA hP
  · first | exact b_020_4_1 A P P' B hA hP | simpa using b_020_4_1 A P P' B hA hP
  · first | exact b_020_4_2 A P P' B hA hP | simpa using b_020_4_2 A P P' B hA hP
  · first | exact b_021_4_0 A P P' B hA hP | simpa using b_021_4_0 A P P' B hA hP
  · first | exact b_021_4_1 A P P' B hA hP | simpa using b_021_4_1 A P P' B hA hP
  · first | exact b_021_4_2 A P P' B hA hP | simpa using b_021_4_2 A P P' B hA hP
  · first | exact b_022_4_0 A P P' B hA hP | simpa using b_022_4_0 A P P' B hA hP
  · first | exact b_022_4_1 A P P' B hA hP | simpa using b_022_4_1 A P P' B hA hP
  · first | exact b_022_4_2 A P P' B hA hP | simpa using b_022_4_2 A P P' B hA hP
  · first | exact b_030_4_0 A P P' B hA hP | simpa using b_030_4_0 A P P' B hA hP
  · first | exact b_030_4_1 A P P' B hA hP | simpa using b_030_4_1 A P P' B hA hP
  · first | exact b_030_4_2 A P P' B hA hP | simpa using b_030_4_2 A P P' B hA hP
  · first | exact b_031_4_0 A P P' B hA hP | simpa using b_031_4_0 A P P' B hA hP
  · first | exact b_031_4_1 A P P' B hA hP | simpa using b_031_4_1 A P P' B hA hP
  · first | exact b_031_4_2 A P P' B hA hP | simpa using b_031_4_2 A P P' B hA hP
  · first | exact b_032_4_0 A P P' B hA hP | simpa using b_032_4_0 A P P' B hA hP
  · first | exact b_032_4_1 A P P' B hA hP | simpa using b_032_4_1 A P P' B hA hP
  · first | exact b_032_4_2 A P P' B hA hP | simpa using b_032_4_2 A P P' B hA hP
  · first | exact b_100_4_0 A P P' B hA hP | simpa using b_100_4_0 A P P' B hA hP
  · first | exact b_100_4_1 A P P' B hA hP | simpa using b_100_4_1 A P P' B hA hP
  · first | exact b_100_4_2 A P P' B hA hP | simpa using b_100_4_2 A P P' B hA hP
  · first | exact b_101_4_0 A P P' B hA hP | simpa using b_101_4_0 A P P' B hA hP
  · first | exact b_101_4_1 A P P' B hA hP | simpa using b_101_4_1 A P P' B hA hP
  · first | exact b_101_4_2 A P P' B hA hP | simpa using b_101_4_2 A P P' B hA hP
  · first | exact b_102_4_0 A P P' B hA hP | simpa using b_102_4_0 A P P' B hA hP
  · first | exact b_102_4_1 A P P' B hA hP | simpa using b_102_4_1 A P P' B hA hP
  · first | exact b_102_4_2 A P P' B hA hP | simpa using b_102_4_2 A P P' B hA hP
  · first | exact b_110_4_0 A P P' B hA hP | simpa using b_110_4_0 A P P' B hA hP
  · first | exact b_110_4_1 A P P' B hA hP | simpa using b_110_4_1 A P P' B hA hP
  · first | exact b_110_4_2 A P P' B hA hP | simpa using b_110_4_2 A P P' B hA hP
  · first | exact b_111_4_0 A P P' B hA hP | simpa using b_111_4_0 A P P' B hA hP
  · first | exact b_111_4_1 A P P' B hA hP | simpa using b_111_4_1 A P P' B hA hP
  · first | exact b_111_4_2 A P P' B hA hP | simpa using b_111_4_2 A P P' B hA hP
  · first | exact b_112_4_0 A P P' B hA hP | simpa using b_112_4_0 A P P' B hA hP
  · first | exact b_112_4_1 A P P' B hA hP | simpa using b_112_4_1 A P P' B hA hP
  · first | exact b_112_4_2 A P P' B hA hP | simpa using b_112_4_2 A P P' B hA hP
  · first | exact b_120_4_0 A P P' B hA hP | simpa using b_120_4_0 A P P' B hA hP
  · first | exact b_120_4_1 A P P' B hA hP | simpa using b_120_4_1 A P P' B hA hP
  · first | exact b_120_4_2 A P P' B hA hP | simpa using b_120_4_2 A P P' B hA hP
  · first | exact b_121_4_0 A P P' B hA hP | simpa using b_121_4_0 A P P' B hA hP
  · first | exact b_121_4_1 A P P' B hA hP | simpa using b_121_4_1 A P P' B hA hP
  · first | exact b_121_4_2 A P P' B hA hP | simpa using b_121_4_2 A P P' B hA hP
  · first | exact b_122_4_0 A P P' B hA hP | simpa using b_122_4_0 A P P' B hA hP
  · first | exact b_122_4_1 A P P' B hA hP | simpa using b_122_4_1 A P P' B hA hP
  · first | exact b_122_4_2 A P P' B hA hP | simpa using b_122_4_2 A P P' B hA hP
  · first | exact b_130_4_0 A P P' B hA hP | simpa using b_130_4_0 A P P' B hA hP
  · first | exact b_130_4_1 A P P' B hA hP | simpa using b_130_4_1 A P P' B hA hP
  · first | exact b_130_4_2 A P P' B hA hP | simpa using b_130_4_2 A P P' B hA hP
  · first | exact b_131_4_0 A P P' B hA hP | simpa using b_131_4_0 A P P' B hA hP
  · first | exact b_131_4_1 A P P' B hA hP | simpa using b_131_4_1 A P P' B hA hP
  · first | exact b_131_4_2 A P P' B hA hP | simpa using b_131_4_2 A P P' B hA hP
  · first | exact b_132_4_0 A P P' B hA hP | simpa using b_132_4_0 A P P' B hA hP
  · first | exact b_132_4_1 A P P' B hA hP | simpa using b_132_4_1 A P P' B hA hP
  · first | exact b_132_4_2 A P P' B hA hP | simpa using b_132_4_2 A P P' B hA hP

end KWRows335R4
