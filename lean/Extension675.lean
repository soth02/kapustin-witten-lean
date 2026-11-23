import Germ675
set_option autoImplicit false
noncomputable section
open Filter Topology KWCoordinateLaplacian KWScalarEnd124
namespace KWHBar675
noncomputable def extension (f : Point → ℝ) (R : ℝ) (p : Point) : ℝ :=
  if 0 < p.2.2 ∧ R ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0
private theorem radius_continuous : Continuous (fun p : Point => rad p.1 p.2.1 p.2.2) := by
  unfold rad
  fun_prop
private theorem exterior_nhds {R : ℝ} {p : Point}
    (hy : 0 < p.2.2) (hr : R < rad p.1 p.2.1 p.2.2) :
    ∀ᶠ q in 𝓝 p, 0 < q.2.2 ∧ R ≤ rad q.1 q.2.1 q.2.2 := by
  have ey : ∀ᶠ q : Point in 𝓝 p, 0 < q.2.2 :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds hy
  have er := (isOpen_lt continuous_const radius_continuous).mem_nhds hr
  filter_upwards [ey, er] with q hqy hqr
  exact ⟨hqy, le_of_lt hqr⟩
private theorem zero_germ {f : Point → ℝ} {R : ℝ} {p : Point}
    (hn : ∀ᶠ q in 𝓝 p, 0 < q.2.2 → R ≤ rad q.1 q.2.1 q.2.2 → f q < 0) :
    extension f R =ᶠ[𝓝 p] (fun _ => 0) := by
  filter_upwards [hn] with q hq
  unfold extension
  split_ifs with h
  · exact max_eq_right (le_of_lt (hq h.1 h.2))
  · rfl
private theorem positive_germ {f : Point → ℝ} {R : ℝ}
    (hc : ContinuousOn f {p : Point | 0 < p.2.2 ∧ R ≤ rad p.1 p.2.1 p.2.2})
    (hn : ∀ q : Point, (q.2.2 = 0 ∨ rad q.1 q.2.1 q.2.2 = R) →
      ∀ᶠ p in 𝓝 q, 0 < p.2.2 → R ≤ rad p.1 p.2.1 p.2.2 → f p < 0)
    {p : Point} (hp : 0 < extension f R p) :
    0 < p.2.2 ∧ R < rad p.1 p.2.1 p.2.2 ∧ 0 < f p ∧
      extension f R =ᶠ[𝓝 p] f := by
  have he : 0 < p.2.2 ∧ R ≤ rad p.1 p.2.1 p.2.2 := by
    by_contra h
    simp [extension, h] at hp
  have hf : 0 < f p := by
    simpa [extension, he, lt_max_iff] using hp
  have hr : R < rad p.1 p.2.1 p.2.2 := by
    refine lt_of_le_of_ne he.2 ?_
    intro h
    have hneg := (hn p (Or.inr h.symm)).self_of_nhds he.1 he.2
    exact (not_lt_of_ge hf.le) hneg
  have hE := exterior_nhds he.1 hr
  have hfc : ContinuousAt f p := (hc p he).continuousAt hE
  have hF : ∀ᶠ q in 𝓝 p, 0 < f q := hfc.eventually (lt_mem_nhds hf)
  refine ⟨he.1, hr, hf, ?_⟩
  filter_upwards [hE, hF] with q hq hqf
  simp [extension, hq, max_eq_left hqf.le]
/-- Literal L4, without an extra supplier binder. -/
theorem leaf4 : KWHBarRoute659.L4 := by
  intro f R hR hc hb hn hj
  change ContinuousOn (extension f R) {p : Point | 0 ≤ p.2.2} ∧ _
  have hcont : ContinuousOn (extension f R) {p : Point | 0 ≤ p.2.2} := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    by_cases hy0 : p.2.2 = 0
    · exact continuousAt_const.congr (zero_germ (hn p (Or.inl hy0))).symm
    by_cases hr0 : rad p.1 p.2.1 p.2.2 = R
    · exact continuousAt_const.congr (zero_germ (hn p (Or.inr hr0))).symm
    have hy : 0 < p.2.2 := lt_of_le_of_ne hp (Ne.symm hy0)
    rcases lt_or_gt_of_ne hr0 with hr | hr
    · have e : ∀ᶠ q in 𝓝 p, rad q.1 q.2.1 q.2.2 < R :=
        (isOpen_lt radius_continuous continuous_const).mem_nhds hr
      have hz : extension f R =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [e] with q hq
        simp [extension, not_le.mpr hq]
      exact continuousAt_const.congr hz.symm
    · have hE := exterior_nhds hy hr
      have hfc : ContinuousAt f p := (hc p ⟨hy, hr.le⟩).continuousAt hE
      have heq : extension f R =ᶠ[𝓝 p] (fun q => max (f q) 0) := by
        filter_upwards [hE] with q hq
        simp [extension, hq]
      exact ContinuousAt.congr (hfc.max continuousAt_const) heq.symm
  refine ⟨hcont, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hb
    refine ⟨max B 0, ?_⟩
    intro p hp
    change extension f R p ≤ max B 0
    unfold extension
    split_ifs with h
    · exact max_le_max (hB p h.1 h.2) le_rfl
    · exact le_max_right _ _
  · intro p hp
    change extension f R p ≤ 0
    simp [extension, hp]
  · intro p hy hp
    change 0 < extension f R p at hp
    obtain ⟨_, hr, hf, he⟩ := positive_germ hc hn hp
    exact (germ_locality he).1.mpr (hj p hy hr hf).1
  · intro p hy hp
    change 0 < extension f R p at hp
    obtain ⟨_, hr, hf, he⟩ := positive_germ hc hn hp
    change 0 ≤ laplacian (extension f R) p
    rw [(germ_locality he).2]
    exact (hj p hy hr hf).2
  · intro p hy hr
    change f p ≤ extension f R p
    simpa [extension, hy, hr] using (le_max_left (f p) 0)
end KWHBar675
