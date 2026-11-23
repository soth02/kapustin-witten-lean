import ScalarBoxShield
import BarrierJoin467

noncomputable section
open Set Filter KWCoordinateLaplacian KWDataExist212 KWBarrier437 KWEJoin467 KWMinimumTarget
open scoped Topology ContDiff

namespace KWScalarBox

/-- Classical solutions trapped by the program's two actual logarithmic barriers. -/
structure TrappedOn (K : Set Point) (u : Point → ℝ) : Prop where
  continuous : ContinuousOn u K
  regular : ContDiffOn ℝ 2 u (interior K)
  equation : ∀ p ∈ interior K, residual u p = 0
  bounds : ∀ p ∈ K, scal p ≤ u p ∧ u p ≤ upper p

theorem TrappedOn.restrict {K L : Set Point} {u : Point → ℝ}
    (h : TrappedOn L u) (hKL : K ⊆ L) : TrappedOn K u :=
  ⟨h.continuous.mono hKL, h.regular.mono (interior_mono hKL),
    fun p hp => h.equation p (interior_mono hKL hp), fun p hp => h.bounds p (hKL hp)⟩

private theorem TrappedOn.slice_eq {K : Set Point} {u : Point → ℝ} (h : TrappedOn K u)
    {p : Point} (hp : p ∈ interior K) : scalarResidual coefficient u p = 0 := by
  have e := (KWRLap453.rlap isOpen_interior h.regular hp).1
  unfold scalarResidual
  rw [e]
  exact h.equation p hp

private theorem one_sided {u v : Point → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : TrappedOn (box t) u) (hv : TrappedOn (box t) v) :
    ∀ p ∈ box t, u p ≤ v p + shield t p := by
  apply KWWeakScalarComparison.weak_comparison (box t) (compact_box t) u
    (fun p => v p + shield t p) coefficient hu.continuous
    (hv.continuous.add (continuous_shield t).continuousOn)
  · exact fun _ hp => (KWRLap453.rlap isOpen_interior hu.regular hp).2
  · exact fun p hp => sliceRegular_add (KWRLap453.rlap isOpen_interior hv.regular hp).2 (shield_jet t p).1
  · intro p hp
    have hy : 0 < p.2.2 := ht.trans_le hp.1.2.2.1
    have h := (hu.bounds p hp.1).2
    have l := (hv.bounds p hp.1).1
    by_cases e : p.2.2 = t
    · have hb := gap_le_height p hy
      have hs := shield_ge_bottom ht hp.1
      rw [e] at hb
      linarith
    · have hs := shield_on_outer_faces ht hp.1 hp.2 e
      have hb := (upper_bounds p hy).2
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
      linarith
  · intro p _
    rw [coefficient_eq]
    positivity
  · exact fun _ hp => (hu.slice_eq hp).ge
  · intro p hp
    have e := hv.slice_eq hp
    have hc : 0 ≤ coefficient p := by rw [coefficient_eq]; positivity
    have hs := shield_ge_bottom ht (interior_subset hp)
    have he : Real.exp (-2*(v p+shield t p)) ≤ Real.exp (-2*v p) :=
      Real.exp_le_exp.mpr (by linarith)
    have hr := (KWRLap453.rlap isOpen_interior hv.regular hp).2
    unfold scalarResidual at e ⊢
    rw [laplacian_add hr (shield_jet t p).1, (shield_jet t p).2]
    linarith [mul_le_mul_of_nonneg_left he hc]

/-- Independent of the boundary values used to produce either solution. -/
theorem box_estimate {u v : Point → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : TrappedOn (box t) u) (hv : TrappedOn (box t) v) {p : Point} (hp : p ∈ box t) :
    |u p-v p| ≤ shield t p :=
  abs_le.mpr ⟨by linarith [one_sided ht hv hu p hp], by linarith [one_sided ht hu hv p hp]⟩

theorem box_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : box t ⊆ box s := by
  have hi := inv_anti₀ hs hst
  intro p hp
  exact ⟨⟨(neg_le_neg hi).trans hp.1.1,hp.1.2.trans hi⟩,
    ⟨(neg_le_neg hi).trans hp.2.1.1,hp.2.1.2.trans hi⟩,hst.trans hp.2.2.1,hp.2.2.2.trans hi⟩

theorem box_in_half {t : ℝ} (ht : 0 < t) : box t ⊆ scalarHalfSpace :=
  fun _ hp => ht.trans_le hp.2.2.1

/-- For each fixed point of the open half-space, all sufficiently small t give boxes containing it. -/
theorem eventually_mem_box {p : Point} (hp : p ∈ scalarHalfSpace) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p ∈ box t := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hy : 0 < p.2.2 := hp
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds hy).filter_mono nhdsWithin_le_nhds,
    hi.eventually_ge_atTop |p.1|, hi.eventually_ge_atTop |p.2.1|,
    hi.eventually_ge_atTop p.2.2] with t ht hty hx hw hy'
  exact ⟨⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩,
    ⟨by linarith [(abs_le.mp hw).1],(abs_le.mp hw).2⟩,hty,hy'⟩

theorem shield_to_zero (p : Point) : Tendsto (fun t => shield t p) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t => shield t p) := by unfold shield; fun_prop
  simpa [shield] using (h.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- A trapped classical solution is unique on the whole physical half-space. -/
theorem eq_on_half {u v : Point → ℝ}
    (hu : TrappedOn scalarHalfSpace u) (hv : TrappedOn scalarHalfSpace v) :
    EqOn u v scalarHalfSpace := by
  intro p hp
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, |u p-v p| ≤ shield t p := by
    filter_upwards [self_mem_nhdsWithin, eventually_mem_box hp] with t ht hm
    exact box_estimate ht (hu.restrict (box_in_half ht)) (hv.restrict (box_in_half ht)) hm
  have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds (shield_to_zero p) h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end KWScalarBox
