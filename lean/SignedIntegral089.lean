/-
Packet 089, LANE C: continuity of the SIGNED Hilbert quadratic integral.

Fully generic: no `Fejer084`, no pair, no radius, no support or collar fact, and
no positivity.  Two families of `ValueVec`-valued maps on the ORIGINAL unit sphere
converge uniformly to limits that are bounded in the REAL Hilbert norm; each
integrand is `σplus`-integrable.  Then the integrals of the signed density
`‖W‖² + ⟪Γ(w) W, V⟫` converge.  The gamma cross term keeps its sign throughout:
it is never replaced by its absolute value and never assumed nonnegative.
-/
import EnergyData089

set_option autoImplicit false

noncomputable section

namespace KWIntegralC089

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085
open KWValueCarrier KWEnergyData089
open scoped RealInnerProductSpace ENNReal

/-- `Γ(n)` is additive, hence subtractive. -/
theorem gammaFiber_sub089 (n : E3) (x y : ValueVec) :
    KWAngularOperator.gammaFiber n (x - y)
      = KWAngularOperator.gammaFiber n x - KWAngularOperator.gammaFiber n y := by
  rw [sub_eq_add_neg, KWAngularOperator.gammaFiber_add,
    KWAngularOperator.gammaFiber_neg, ← sub_eq_add_neg]

/-- **The pointwise estimate.**  The signed density moves by at most `ε (4B+2)`
when both arguments move by less than `ε ≤ 1` and the limits are `B`-bounded. -/
theorem pointwise_bound089 (n : sphere (0 : E3) 1) (a b x y : ValueVec) (B ε : ℝ)
    (hB : 0 ≤ B) (hεpos : 0 < ε) (hε1 : ε ≤ 1)
    (hb : ‖b‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hab : ‖a - b‖ < ε) (hxy : ‖x - y‖ < ε) :
    |(‖a‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) a) x))
        - (‖b‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) y))|
      ≤ ε * (4 * B + 2) := by
  have hna : ‖a‖ ≤ B + ε := by
    have h := norm_sub_norm_le a b
    linarith
  have hnx : ‖x‖ ≤ B + ε := by
    have h := norm_sub_norm_le x y
    linarith
  have hnb : (0 : ℝ) ≤ ‖b‖ := norm_nonneg b
  have hnaa : (0 : ℝ) ≤ ‖a‖ := norm_nonneg a
  have hnxx : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  -- (1) the square block
  have h1 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ε * (2 * B + ε) := by
    have habs : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    have hrw : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ ‖a‖ + ‖b‖), ← abs_mul]
      congr 1
      ring
    rw [hrw]
    refine mul_le_mul (le_of_lt (lt_of_le_of_lt habs hab)) (by linarith)
      (by linarith) (le_of_lt hεpos)
  -- (2) the signed cross block
  have hsplit : (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) a) x)
      - (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) y)
      = (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) (a - b)) x)
        + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) (x - y)) := by
    rw [gammaFiber_sub089, inner_sub_left, inner_sub_right]
    ring
  have e1 : |(@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) (a - b)) x)|
      ≤ ε * (B + ε) := by
    have hc : |(@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) (a - b)) x)|
        ≤ ‖KWAngularOperator.gammaFiber (n : E3) (a - b)‖ * ‖x‖ :=
      abs_real_inner_le_norm _ _
    rw [KWAngularOperator.gammaFiber_norm_sphere] at hc
    refine hc.trans ?_
    exact mul_le_mul (le_of_lt hab) hnx hnxx (le_of_lt hεpos)
  have e2 : |(@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) (x - y))|
      ≤ B * ε := by
    have hc : |(@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) (x - y))|
        ≤ ‖KWAngularOperator.gammaFiber (n : E3) b‖ * ‖x - y‖ :=
      abs_real_inner_le_norm _ _
    rw [KWAngularOperator.gammaFiber_norm_sphere] at hc
    refine hc.trans ?_
    exact mul_le_mul hb (le_of_lt hxy) (norm_nonneg _) hB
  have h2 : |(@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) a) x)
      - (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) y)|
      ≤ ε * (B + ε) + B * ε := by
    rw [hsplit]
    exact (abs_add _ _).trans (by linarith)
  -- (3) assemble
  have hcombine : (‖a‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) a) x))
      - (‖b‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) y))
      = (‖a‖ ^ 2 - ‖b‖ ^ 2)
        + ((@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) a) x)
            - (@inner ℝ _ _ (KWAngularOperator.gammaFiber (n : E3) b) y)) := by
    ring
  rw [hcombine]
  refine (abs_add _ _).trans ?_
  have hsq : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 (le_of_lt hεpos)
  nlinarith [h1, h2, hsq]

/-- **P089 lane C.**  Uniform convergence of the two families, a sup bound on the
two LIMITS and integrability of every integrand force the SIGNED energy integrals
to converge. -/
theorem signed_energy_tendsto089
    (VN WN : ℕ → sphere (0 : E3) 1 → ValueVec) (V W : sphere (0 : E3) 1 → ValueVec)
    (B : ℝ) (hB : 0 ≤ B) (hBV : SupBound089 V B) (hBW : SupBound089 W B)
    (hV : UnifTo089 VN V) (hW : UnifTo089 WN W)
    (hIN : ∀ N : ℕ, Integrable (fun w : sphere (0 : E3) 1 =>
      ‖WN N w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (WN N w)) (VN N w))) σplus)
    (hI0 : Integrable (fun w : sphere (0 : E3) 1 =>
      ‖W w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (W w)) (V w))) σplus) :
    Filter.Tendsto
      (fun N : ℕ => ∫ w : sphere (0 : E3) 1,
        (‖WN N w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (WN N w)) (VN N w))) ∂σplus)
      Filter.atTop
      (nhds (∫ w : sphere (0 : E3) 1,
        (‖W w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (W w)) (V w))) ∂σplus)) := by
  have hmu : (0 : ℝ) ≤ σplus.real Set.univ := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro η hη
  set K : ℝ := (4 * B + 2) * σplus.real Set.univ + 1 with hKdef
  have hKpos : 0 < K := by nlinarith
  have hεpos : 0 < η / (2 * K) := by positivity
  set ε : ℝ := min 1 (η / (2 * K)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos hεpos
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ η / (2 * K) := min_le_right _ _
  filter_upwards [hV ε hε0, hW ε hε0] with N hVN hWN
  have hpt : ∀ w : sphere (0 : E3) 1,
      ‖(fun w : sphere (0 : E3) 1 =>
          (‖WN N w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (WN N w)) (VN N w)))
            - (‖W w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (W w)) (V w)))) w‖
        ≤ ε * (4 * B + 2) := by
    intro w
    simpa [Real.norm_eq_abs] using
      pointwise_bound089 w (WN N w) (W w) (VN N w) (V w) B ε hB hε0 hε1
        (hBW w) (hBV w) (hWN w) (hVN w)
  have hbound := norm_integral_le_of_norm_le_const (μ := σplus)
    (Filter.Eventually.of_forall hpt)
  rw [integral_sub (hIN N) hI0] at hbound
  have hstep : |(∫ w : sphere (0 : E3) 1,
        (‖WN N w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (WN N w)) (VN N w))) ∂σplus)
      - (∫ w : sphere (0 : E3) 1,
        (‖W w‖ ^ 2 + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (W w)) (V w))) ∂σplus)|
      ≤ ε * (4 * B + 2) * σplus.real Set.univ := by
    simpa [Real.norm_eq_abs] using hbound
  rw [Real.dist_eq]
  have hKle : ε * (4 * B + 2) * σplus.real Set.univ ≤ ε * K := by nlinarith
  have hfin : ε * K ≤ η / 2 := by
    have := mul_le_mul_of_nonneg_right hε2 (le_of_lt hKpos)
    calc ε * K ≤ (η / (2 * K)) * K := this
      _ = η / 2 := by field_simp; ring
  linarith
end KWIntegralC089
