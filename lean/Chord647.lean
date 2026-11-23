import Controls646

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWCH647
open KWP7Ball459 KWHGrad609 KWSBM646

/-- The single-axis integrand of ChordIBP646 (axis i, one scalar field g). -/
def chordF (i : Fin 3) (g : Space → ℝ) (y : Space) : ℝ :=
  -(y i) * g y + (1 - ‖y‖ ^ 2) / 2 * fderiv ℝ g y (axis i)

/-- Single-axis chord identity (the i-th summand of ChordIBP646 for one field). -/
def AxisIBP647 (i : Fin 3) : Prop :=
  ∀ (g : Space → ℝ) (U : Set Space), IsOpen U → Metric.closedBall (0 : Space) 1 ⊆ U →
    DifferentiableOn ℝ g U → ContinuousOn (fun y => fderiv ℝ g y (axis i)) U →
    ∫ y in Metric.ball (0 : Space) 1, chordF i g y = 0

theorem axis_apply (i j : Fin 3) : (axis i) j = if j = i then 1 else 0 := by
  simp [axis, EuclideanSpace.single_apply]

theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis]

theorem norm_sq_chord (i : Fin 3) (c : Space) (hc : c i = 0) (t : ℝ) :
    ‖c + t • axis i‖ ^ 2 = ‖c‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, norm_axis]
  have : inner c (axis i) = (0 : ℝ) := by
    simp [axis, EuclideanSpace.inner_single_right, hc]
  rw [this]; simp [sq_abs]

theorem chordF_cont (i : Fin 3) (g : Space → ℝ) (U : Set Space) (hB : Metric.closedBall (0 : Space) 1 ⊆ U)
    (hd : DifferentiableOn ℝ g U) (hc : ContinuousOn (fun y => fderiv ℝ g y (axis i)) U) :
    ContinuousOn (chordF i g) (Metric.closedBall (0 : Space) 1) := by
  have hg : ContinuousOn g (Metric.closedBall (0 : Space) 1) := hd.continuousOn.mono hB
  have hi : Continuous (fun y : Space => y i) := (EuclideanSpace.proj i).continuous
  unfold chordF
  exact ((hi.neg.continuousOn).mul hg).add
    ((((continuous_const.sub (continuous_norm.pow 2)).div_const 2).continuousOn).mul (hc.mono hB))

/-- One chord: for c with c i = 0, the integral along t of the indicator of the ball is 0. -/
theorem chord_zero (i : Fin 3) (g : Space → ℝ) (U : Set Space) (hU : IsOpen U)
    (hB : Metric.closedBall (0 : Space) 1 ⊆ U) (hd : DifferentiableOn ℝ g U)
    (hcont : ContinuousOn (fun y => fderiv ℝ g y (axis i)) U) (c : Space) (hc : c i = 0) :
    ∫ t : ℝ, (Metric.ball (0 : Space) 1).indicator (chordF i g) (c + t • axis i) = 0 := by
  have hmem : ∀ t : ℝ, c + t • axis i ∈ Metric.ball (0 : Space) 1 ↔ t ^ 2 < 1 - ‖c‖ ^ 2 := by
    intro t
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_chord i c hc t]
    constructor <;> intro h <;> linarith
  by_cases hc1 : 1 ≤ ‖c‖ ^ 2
  · have : ∀ t : ℝ, (Metric.ball (0 : Space) 1).indicator (chordF i g) (c + t • axis i) = 0 := by
      intro t
      apply Set.indicator_of_not_mem
      rw [hmem]; nlinarith [sq_nonneg t]
    simp [this]
  push_neg at hc1
  set s := Real.sqrt (1 - ‖c‖ ^ 2) with hs
  have hs2 : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hset : ∀ t : ℝ, c + t • axis i ∈ Metric.ball (0 : Space) 1 ↔ t ∈ Set.Ioo (-s) s := by
    intro t
    rw [hmem, ← hs2, Set.mem_Ioo, ← abs_lt, sq_lt_sq, abs_of_pos hs0]
  have hind : (fun t : ℝ => (Metric.ball (0 : Space) 1).indicator (chordF i g) (c + t • axis i)) =
      (Set.Ioo (-s) s).indicator (fun t => chordF i g (c + t • axis i)) := by
    funext t
    by_cases ht : t ∈ Set.Ioo (-s) s
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hset t).2 ht)]
    · rw [Set.indicator_of_not_mem ht, Set.indicator_of_not_mem (fun h => ht ((hset t).1 h))]
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  -- the chord maps [-s, s] into the closed ball
  have hin : ∀ t ∈ Set.uIcc (-s) s, c + t • axis i ∈ U := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
    apply hB
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_chord i c hc t]
    nlinarith
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c + t • axis i) (axis i) t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const (axis i)).const_add c
  set φ : ℝ → ℝ := fun t => (s ^ 2 - t ^ 2) / 2 * g (c + t • axis i) with hφ
  have hderiv : ∀ t ∈ Set.uIcc (-s) s, HasDerivAt φ (chordF i g (c + t • axis i)) t := by
    intro t ht
    have hgd : HasFDerivAt g (fderiv ℝ g (c + t • axis i)) (c + t • axis i) :=
      ((hd _ (hin t ht)).differentiableAt (hU.mem_nhds (hin t ht))).hasFDerivAt
    have h1 := hgd.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun t : ℝ => (s ^ 2 - t ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).const_sub (s ^ 2)).div_const 2
      convert this using 1; push_cast; ring
    have h3 := h2.mul h1
    convert h3 using 1
    unfold chordF
    have hci : (c + t • axis i) i = t := by
      simp [axis_apply, hc]
    rw [hci, norm_sq_chord i c hc t, hs2]
    simp only [Function.comp]
    ring
  have hint : IntervalIntegrable (fun t => chordF i g (c + t • axis i)) volume (-s) s := by
    apply ContinuousOn.intervalIntegrable
    apply (chordF_cont i g U hB hd hcont).comp (Continuous.continuousOn (by fun_prop))
    intro t ht
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_chord i c hc t]
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [hφ]
  have : s ^ 2 - s ^ 2 = (0 : ℝ) := sub_self _
  have : s ^ 2 - (-s) ^ 2 = (0 : ℝ) := by ring
  simp [*]

end KWCH647
