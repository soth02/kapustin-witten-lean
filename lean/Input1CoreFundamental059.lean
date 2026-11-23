import Input1DiskSquareTransfer1579
set_option autoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace Input1CoreFundamental059

theorem eq_zero_of_core_testing
    (hpos : ∀ s : Set Sphere, IsOpen s → s.Nonempty → s ⊆ upper → 0 < area s)
    (g : Sphere → V) (hg : Continuous g)
    (W : Set Sphere) (hW : IsOpen W) (hWu : W ⊆ upper)
    (h : ∀ eta : Core, tsupport eta.val ⊆ W →
      (∫ p : Sphere, ⟪g p, eta.val p⟫_ℝ ∂area) = 0) :
    ∀ p ∈ W, g p = 0 := by
  haveI : IsFiniteMeasure area := area_finite
  intro p hp
  by_contra hn
  let v := g p
  have hv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let U : Set Sphere := W ∩ {q | ‖v‖ ^ 2 / 2 < ⟪g q, v⟫_ℝ}
  have hU : IsOpen U := hW.inter (isOpen_lt continuous_const (hg.inner continuous_const))
  have hpU : p ∈ U := by
    refine ⟨hp, ?_⟩
    change ‖v‖ ^ 2 / 2 < ⟪v, v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  have hpO : p.val ∈ O := by change p ∈ Subtype.val ⁻¹' O; rw [hOU]; exact hpU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO p.val hpO
  let b : ContDiffBump p.val := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let f : Sphere → V := fun q => b q.val • v
  have hloc : ∀ q : Sphere, dist q.val p.val ≤ r / 2 → q ∈ U := by
    intro q hq
    rw [← hOU]
    exact hball (show dist q.val p.val < r from lt_of_le_of_lt hq (by linarith))
  have hsupp : tsupport f ⊆ {q : Sphere | dist q.val p.val ≤ r / 2} := by
    apply closure_minimal
    · intro q hq
      have hb : b q.val ≠ 0 := by
        intro hz
        exact hq (by simp [f, hz])
      have hmem : q.val ∈ Function.support b := hb
      rw [b.support_eq] at hmem
      exact le_of_lt (show dist q.val p.val < r / 2 from hmem)
    · exact isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const
  have hfU : tsupport f ⊆ U := fun q hq => hloc q (hsupp hq)
  let eta : Core := ⟨f, ⟨⟨fun q => b q • v, b.contDiff.smul contDiff_const, fun _ => rfl⟩,
    HasCompactSupport.of_compactSpace _, fun q hq => hWu (hfU hq).1⟩⟩
  have hfcont : Continuous f := (b.continuous.comp continuous_subtype_val).smul continuous_const
  have hi : Integrable (fun q => ⟪g q, f q⟫_ℝ) area :=
    (hg.inner hfcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ fun q => ⟪g q, f q⟫_ℝ := by
    intro q
    change 0 ≤ ⟪g q, b q.val • v⟫_ℝ
    rw [real_inner_smul_right]
    by_cases hb : b q.val = 0
    · simp [hb]
    · have hq := hfU (subset_tsupport f (show q ∈ Function.support f from by
        exact smul_ne_zero hb hn))
      exact mul_nonneg b.nonneg (le_of_lt (lt_trans (by linarith : 0 < ‖v‖ ^ 2 / 2) hq.2))
  let S : Set Sphere := {q | dist q.val p.val < r / 4}
  have hS : IsOpen S := isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  have hpS : p ∈ S := by change dist p.val p.val < r / 4; simp; linarith
  have hSU : S ⊆ U := fun q hq => hloc q (by change dist q.val p.val < r / 4 at hq; linarith)
  have hSsupport : S ⊆ Function.support (fun q => ⟪g q, f q⟫_ℝ) := by
    intro q hq
    have hb : b q.val = 1 := b.one_of_mem_closedBall
      (show dist q.val p.val ≤ r / 4 from le_of_lt hq)
    have hqU := hSU hq
    change ⟪g q, b q.val • v⟫_ℝ ≠ 0
    rw [hb, one_smul]
    exact ne_of_gt (lt_trans (by linarith : 0 < ‖v‖ ^ 2 / 2) hqU.2)
  have hpositive : 0 < ∫ q, ⟪g q, f q⟫_ℝ ∂area :=
    (integral_pos_iff_support_of_nonneg hnonneg hi).mpr
      (lt_of_lt_of_le (hpos S hS ⟨p, hpS⟩ (fun q hq => hWu (hSU hq).1))
        (measure_mono hSsupport))
  have hz := h eta (fun q hq => (hfU hq).1)
  exact (ne_of_gt hpositive) hz

end Input1CoreFundamental059
