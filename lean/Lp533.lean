import First533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem eBall_measurable (a : Point) (R : ℝ) : MeasurableSet (eBall a R) := by
  apply IsOpen.measurableSet
  apply isOpen_lt
  · unfold sqDist; fun_prop
  · exact continuous_const

theorem lp4_uniform (lo hi : Point → ℝ) (hbar : BarrierHyp lo hi)
    (L U v : ℕ → Point → ℝ)
    (hpair : ∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n))
    (hv : KWS4S5.S4Family L U v)
    (a : Point) (R : ℝ) (hR : 0 < R) (hH : eClosedBall a R ⊆ scalarHalfSpace) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∃ N : ℕ, ∀ n ≥ N,
      lp4 (v n) (eBall a R) + lp4 (classicalLap (v n)) (eBall a R) ≤ B := by
  have hK := eClosedBall_compact a R hR.le
  obtain ⟨C, N, hC⟩ := s4_uniform_sup lo hi hbar L U v hpair hv _ hK hH
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (f := coefficient) (coefficient_smooth.continuousOn.mono hH)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (compact_exhaustion _ hK hH)
  let V : ℝ≥0∞ := MeasureTheory.volume (eBall a R) ^ (1/4 : ℝ)
  have hV : V < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    exact ((MeasureTheory.measure_mono (eBall_subset_closed a R)).trans_lt (show MeasureTheory.volume (eClosedBall a R) < ⊤ from hK.measure_lt_top)).ne
  refine ⟨V * ENNReal.ofReal C + V * ENNReal.ofReal (max D 0 * Real.exp (2 * C)),
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hV ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top hV ENNReal.ofReal_lt_top⟩, max N (max M 2), ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left M 2) (le_trans (le_max_right N _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right M 2) (le_trans (le_max_right N _) hn)
  apply add_le_add
  · exact lp4_le_of_bound (eBall_measurable a R) (fun p hp => hC n hnN p (eBall_subset_closed a R hp))
  · apply lp4_le_of_bound (eBall_measurable a R)
    intro p hp
    have hpc := eBall_subset_closed a R hp
    rw [lap_eq_rhs hv hn2 (hM n hnM hpc), abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    have hc := hC n hnN p hpc
    have hd : |coefficient p| ≤ max D 0 := (by simpa using hD p hpc : |coefficient p| ≤ D).trans (le_max_left D 0)
    exact mul_le_mul hd (Real.exp_le_exp.2 (by linarith [(abs_le.1 hc).1]))
      (Real.exp_pos _).le (le_max_right D 0)
end KWS4S5R3
