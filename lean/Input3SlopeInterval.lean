import Input3NearActionSuppliers

open Set Filter
open scoped Topology
set_option autoImplicit false
namespace Input3NearSlope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem interval_bound {f : ℝ → E} {a b L : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ L) :
    ‖f b - f a‖ ≤ L * (b-a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have inner (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
      ‖f y-f x‖ ≤ L*‖y-x‖ :=
    (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2) hx hy
  have closed (x : ℝ) (hx : x ∈ Icc a b) : NeBot (𝓝[Ioo a b] x) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rwa [closure_Ioo h.ne]
  have extend (x : ℝ) (hx : x ∈ Icc a b) : Tendsto f (𝓝[Ioo a b] x) (𝓝 (f x)) :=
    (hc x hx).mono Ioo_subset_Icc_self
  have ha : a ∈ Icc a b := ⟨le_rfl,h.le⟩
  have hb : b ∈ Icc a b := ⟨h.le,le_rfl⟩
  haveI := closed a ha
  haveI := closed b hb
  have left (y : ℝ) (hy : y ∈ Ioo a b) : ‖f y-f a‖ ≤ L*‖y-a‖ := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (extend a ha)).norm)
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (continuousWithinAt_id.tendsto)).norm))
    filter_upwards [self_mem_nhdsWithin] with x hx using inner x y hx hy
  rw [← abs_of_nonneg (sub_nonneg.mpr h.le), ← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto (((extend b hb).sub tendsto_const_nhds).norm)
    (tendsto_const_nhds.mul (((continuousWithinAt_id.tendsto).sub tendsto_const_nhds).norm))
  filter_upwards [self_mem_nhdsWithin] with y hy using left y hy

/-- A continuous Banach-valued curve has the usual slope bound across one exceptional point. -/
theorem across_seam {f : ℝ → E} {a b s L : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ L) :
    ‖f b - f a‖ ≤ L * (b-a) := by
  by_cases hs : s ∈ Ioo a b
  · have h₁ := interval_bound hs.1.le (hc.mono (Icc_subset_Icc_right hs.2.le))
      (fun t ht => hd t ⟨ht.1,ht.2.trans hs.2⟩ ht.2.ne)
    have h₂ := interval_bound hs.2.le (hc.mono (Icc_subset_Icc_left hs.1.le))
      (fun t ht => hd t ⟨hs.1.trans ht.1,ht.2⟩ ht.1.ne')
    calc
      ‖f b - f a‖ ≤ ‖f b-f s‖ + ‖f s-f a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  · exact interval_bound hab hc fun t ht => hd t ht (fun e => hs (e ▸ ht))

end Input3NearSlope
