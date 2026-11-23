import ScalarBoxComparison
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Set Filter KWCoordinateLaplacian KWDataExist212 KWBarrier437 KWMinimumTarget
open scoped Topology
namespace KWScalarBox

def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_tends : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall step_pos⟩

theorem nested {n m : ℕ} (h : n ≤ m) : box (step n) ⊆ box (step m) := by
  apply box_antitone (step_pos _)
  unfold step
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

theorem interior_exhausts {p : Point} (hp : p ∈ scalarHalfSpace) :
    ∀ᶠ n : ℕ in atTop, p ∈ interior (box (step n)) := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hy : 0 < p.2.2 := hp
  filter_upwards [step_tends.eventually ((eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds),
    (hi.comp step_tends).eventually_gt_atTop |p.1|, (hi.comp step_tends).eventually_gt_atTop |p.2.1|,
    (hi.comp step_tends).eventually_gt_atTop p.2.2] with n h0 hx hw hy'
  simp only [box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
  exact ⟨abs_lt.mp hx,abs_lt.mp hw,h0,hy'⟩

theorem compact_in_box {K : Set Point} (hK : IsCompact K) (hhalf : K ⊆ scalarHalfSpace) :
    ∃ n, K ⊆ interior (box (step n)) := by
  apply hK.elim_directed_cover (fun n => interior (box (step n))) (fun _ => isOpen_interior)
  · intro p hp
    obtain ⟨n,hn⟩ := (interior_exhausts (hhalf hp)).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  · exact fun i j => ⟨max i j,interior_mono (nested (le_max_left _ _)),interior_mono (nested (le_max_right _ _))⟩

private theorem cauchy_at {f : ℕ → Point → ℝ} (hf : ∀ n, TrappedOn (box (step n)) (f n))
    {p : Point} (hp : p ∈ scalarHalfSpace) : CauchySeq (fun n => f n p) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hsmall := ((shield_to_zero p).comp step_tends).eventually (gt_mem_nhds hε)
  obtain ⟨N,hN,hpN⟩ := (hsmall.and (interior_exhausts hp)).exists
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact (box_estimate (step_pos N) ((hf i).restrict (nested hi)) ((hf j).restrict (nested hj))
    (interior_subset hpN)).trans_lt hN

/-- A fixed compact box has a common error bound tending to zero. -/
theorem shield_on_box {s : ℝ} (hs : 0 < s) (t : ℝ) (ht : 0 ≤ t) {p : Point} (hp : p ∈ box s) :
    shield t p ≤ t + 2*(t*s⁻¹)^2 + 3*t*s⁻¹ := by
  have hx : |p.1| ≤ s⁻¹ := abs_le.mpr hp.1
  have hw : |p.2.1| ≤ s⁻¹ := abs_le.mpr hp.2.1
  have hx' : (t*p.1)^2 ≤ (t*s⁻¹)^2 := by
    have h := mul_le_mul_of_nonneg_left hx ht
    have hh : |t*p.1| ≤ t*s⁻¹ := by simpa [abs_mul,abs_of_nonneg ht] using h
    simpa using (sq_le_sq₀ (abs_nonneg (t*p.1)) (mul_nonneg ht (inv_nonneg.mpr hs.le))).2 hh
  have hw' : (t*p.2.1)^2 ≤ (t*s⁻¹)^2 := by
    have h := mul_le_mul_of_nonneg_left hw ht
    have hh : |t*p.2.1| ≤ t*s⁻¹ := by simpa [abs_mul,abs_of_nonneg ht] using h
    simpa using (sq_le_sq₀ (abs_nonneg (t*p.2.1)) (mul_nonneg ht (inv_nonneg.mpr hs.le))).2 hh
  have hz := mul_le_mul_of_nonneg_left hp.2.2.2 ht
  unfold shield
  nlinarith [sq_nonneg (t*p.2.2)]

/-- Any sequence of classical finite-box solutions converges to a single continuous trapped
field, uniformly on each interior compact set, with a pointwise error on its whole box. -/
theorem exhaustion_limit {f : ℕ → Point → ℝ} (hf : ∀ n, TrappedOn (box (step n)) (f n)) :
    ∃ u : Point → ℝ, ContinuousOn u scalarHalfSpace ∧
      (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ upper p) ∧
      (∀ n p, p ∈ box (step n) → |f n p - u p| ≤ shield (step n) p) ∧
      ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → TendstoUniformlyOn f u atTop K := by
  classical
  let u : Point → ℝ := fun p => if h : p ∈ scalarHalfSpace then
    (cauchySeq_tendsto_of_complete (cauchy_at hf h)).choose else 0
  have hlim (p : Point) (hp : p ∈ scalarHalfSpace) : Tendsto (fun n => f n p) atTop (𝓝 (u p)) := by
    simpa only [u,dif_pos hp] using (cauchySeq_tendsto_of_complete (cauchy_at hf hp)).choose_spec
  have bounds (p : Point) (hp : p ∈ scalarHalfSpace) : scal p ≤ u p ∧ u p ≤ upper p := by
    have he := (interior_exhausts hp).mono fun n hn => (hf n).bounds p (interior_subset hn)
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hlim p hp) (he.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (hlim p hp) tendsto_const_nhds (he.mono fun _ h => h.2)⟩
  have err (n : ℕ) (p : Point) (hp : p ∈ box (step n)) : |f n p - u p| ≤ shield (step n) p := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hlim p (box_in_half (step_pos _) hp))).abs)
      tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n] with j hj
    exact box_estimate (step_pos _) (hf n) ((hf j).restrict (nested hj)) hp
  have unif (N : ℕ) : TendstoUniformlyOn f u atTop (box (step N)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let s := step N
    have hc : Continuous (fun t : ℝ => t+2*(t*s⁻¹)^2+3*t*s⁻¹) := by fun_prop
    have hz : Tendsto (fun n => step n+2*(step n*s⁻¹)^2+3*step n*s⁻¹) atTop (𝓝 0) := by
      simpa only [zero_mul,zero_pow (by decide : 2≠0),mul_zero,add_zero]
        using (hc.continuousAt (x := 0)).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop N,hz.eventually (gt_mem_nhds hε)] with n hn hne p hp
    rw [Real.dist_eq,abs_sub_comm]
    exact ((err n p (nested hn hp)).trans (shield_on_box (step_pos N) _ (step_pos n).le hp)).trans_lt hne
  refine ⟨u,?_,bounds,err,?_⟩
  · intro p hp
    obtain ⟨N,hN⟩ := (interior_exhausts hp).exists
    have hc : ContinuousOn u (box (step N)) :=
      (unif N).continuousOn (show ∀ᶠ n in atTop, ContinuousOn (f n) (box (step N)) from
        (eventually_ge_atTop N).mono fun n hn => (hf n).continuous.mono (nested hn))
    exact (hc.continuousAt (mem_interior_iff_mem_nhds.mp hN)).continuousWithinAt
  · intro K hK hhalf
    obtain ⟨N,hN⟩ := compact_in_box hK hhalf
    exact (unif N).mono (hN.trans interior_subset)

end KWScalarBox
