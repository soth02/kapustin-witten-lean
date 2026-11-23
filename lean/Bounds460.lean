import Representative460
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWRep460
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370 KWSeam449 KWSeam435 KWSeam435S

theorem norm_lift_offgrid (k : ℕ) (mu : ℝ) (v : HmuSub k mu)
    {p : Point} (hp : p ∈ Slab) (hoff : p ∉ SeamGrid k) :
    ‖lift k (v : MState k) p‖ ≤ ‖weight mu p‖ * ‖mkH k mu v‖ := by
  obtain ⟨z, q, hq, rfl⟩ := translate_cover k p hp hoff
  rw [lift_shift, lift_weight_PhiF k mu v hq, norm_smul]
  have he : weight mu (shift k z q) = weight mu q := by
    unfold weight
    rw [shift_height]
  rw [he]
  exact mul_le_mul_of_nonneg_left (PhiF_le _ hq) (norm_nonneg _)

theorem norm_lift_slab (k : ℕ) (mu : ℝ) (v : HmuSub k mu)
    {p : Point} (hp : p ∈ Slab) :
    ‖lift k (v : MState k) p‖ ≤ ‖weight mu p‖ * ‖mkH k mu v‖ := by
  obtain ⟨w, hw⟩ := (grid_good (seamZ k) (seamZ_isolated k) p).nonempty
  have hr : Continuous (fun t : ℝ => p + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [zero_smul, add_zero] using (hr.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • w ∈ Slab :=
    ht.eventually (Slab_open.mem_nhds hp)
  have hv : ContinuousAt (lift k (v : MState k)) p :=
    v.2.1.continuousOn.continuousAt (Slab_open.mem_nhds hp)
  have hb : ContinuousAt (weight mu) p :=
    (weight_smooth mu).continuousOn.continuousAt (Slab_open.mem_nhds hp)
  apply le_of_tendsto_of_tendsto (hv.tendsto.comp ht).norm
    ((hb.tendsto.comp ht).norm.mul_const ‖mkH k mu v‖)
  filter_upwards [hmem, hw] with t hts hto
  exact norm_lift_offgrid k mu v hts hto

theorem lift_sub (k : ℕ) (v w : MState k) :
    lift k (v - w) = lift k v - lift k w := by
  funext p
  simp only [lift, Pi.sub_apply]
  split_ifs <;> simp

theorem lift_cauchy (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e)
    {p : Point} (hp : p ∈ Slab) :
    CauchySeq (fun n => lift k (u n) p) := by
  rw [Metric.cauchySeq_iff]
  intro e he
  have hC := norm_nonneg (weight mu p)
  obtain ⟨N, hN⟩ := hc (e / (‖weight mu p‖ + 1)) (div_pos he (by positivity))
  refine ⟨N, fun m hm n hn => ?_⟩
  let v : HmuSub k mu := ⟨u m - u n, (HmuSub k mu).sub_mem (hu m) (hu n)⟩
  have hb := norm_lift_slab k mu v hp
  have hpos : 0 ≤ hmuNorm k (1/3) mu (u m - u n) := by
    rw [← norm_mkH v]
    exact norm_nonneg _
  have hlt := (lt_div_iff₀ (show 0 < ‖weight mu p‖ + 1 by positivity)).mp (hN m hm n hn)
  rw [norm_mkH] at hb
  change ‖lift k (u m - u n) p‖ ≤ _ at hb
  rw [lift_sub, Pi.sub_apply] at hb
  rw [dist_eq_norm]
  nlinarith

theorem hval (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    ∀ p ∈ Slab, Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k (rep k u) p)) := by
  intro p hp
  rw [lift_rep k u hp]
  exact (lift_cauchy k mu u hu hc hp).tendsto_limUnder
end KWRep460