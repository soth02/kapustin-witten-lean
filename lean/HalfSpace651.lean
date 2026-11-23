import Family651
set_option autoImplicit false
noncomputable section
namespace KWComparison651
open Set Filter KWCoordinateLaplacian KWQuadraticPerturbation
open scoped Topology

/-- Comparison on a truncated upper half-ball with the polynomial barrier. -/
theorem halfBall_barrier_bound (w : Point → ℝ) (L t : ℝ) (hL : 0 ≤ L) (ht : 0 < t)
    (hc : ContinuousOn w {p | 0 ≤ p.2.2})
    (hb : ∀ p, 0 ≤ p.2.2 → w p ≤ L)
    (hf : ∀ p, p.2.2 = 0 → w p ≤ 0)
    (hr : ∀ p, 0 < p.2.2 → 0 < w p → SliceRegular w p)
    (hl : ∀ p, 0 < p.2.2 → 0 < w p → 0 ≤ laplacian w p)
    (p : Point) (hy : 0 ≤ p.2.2) (hp : t^2 * normSq p ≤ 1) :
    w p ≤ scaledBarrier L t p := by
  let K : Set Point := roundClosed (1/t) ∩ {q | 0 ≤ q.2.2}
  have hK : IsCompact K := (roundClosed_compact (1/t) (by positivity)).inter_right
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
  have hscale : ∀ q : Point, q ∈ roundClosed (1/t) ↔ t^2 * normSq q ≤ 1 := by
    intro q
    change normSq q ≤ (1/t)^2 ↔ _
    rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos ht)]
    rw [mul_comm]
  have hnonneg : ∀ q ∈ K, 0 ≤ scaledBarrier L t q :=
    fun q hq => scaledBarrier_nonnegative L t hL q ((hscale q).mp hq.1)
  apply compact_positive_comparison K hK w (scaledBarrier L t)
    (hc.mono (fun _ hq => hq.2)) (scaledBarrier_continuous L t).continuousOn
    (fun q hq hpos => ?_) (fun q hq => ?_) (fun q hq hpos => ?_) p
    ⟨(hscale p).mpr hp, hy⟩
  · have hqK := interior_subset hq
    have hw : 0 < w q := lt_of_le_of_lt (hnonneg q hqK) hpos
    have hqy : 0 < q.2.2 := by
      by_contra hn
      have he : q.2.2 = 0 := le_antisymm (le_of_not_gt hn) hqK.2
      linarith [hf q he]
    exact ⟨hr q hqy hw, (scaledBarrier_jets L t q).1⟩
  · have hqK := hq.1
    by_cases hz : q.2.2 = 0
    · exact (hf q hz).trans (hnonneg q hqK)
    have hqy : 0 < q.2.2 := lt_of_le_of_ne hqK.2 (Ne.symm hz)
    have he : normSq q = (1/t)^2 := by
      apply le_antisymm hqK.1
      by_contra hn
      have hs : q ∈ {z : Point | normSq z < (1/t)^2 ∧ 0 < z.2.2} :=
        ⟨lt_of_not_ge hn, hqy⟩
      have ho : IsOpen {z : Point | normSq z < (1/t)^2 ∧ 0 < z.2.2} :=
        (isOpen_lt normSq_continuous continuous_const).inter
          (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
      have hsub : {z : Point | normSq z < (1/t)^2 ∧ 0 < z.2.2} ⊆ K := by
        intro z hz
        exact ⟨hz.1.le, hz.2.le⟩
      exact hq.2 (interior_maximal hsub ho hs)
    have he' : t^2 * normSq q = 1 := by rw [he]; field_simp
    exact (hb q hqK.2).trans (scaledBarrier_cap L t hL ht.le q hqK.2 he')
  · have hqK := interior_subset hq
    have hw : 0 < w q := lt_of_le_of_lt (hnonneg q hqK) hpos
    have hqy : 0 < q.2.2 := by
      by_contra hn
      have he : q.2.2 = 0 := le_antisymm (le_of_not_gt hn) hqK.2
      linarith [hf q he]
    rw [(scaledBarrier_jets L t q).2]
    exact hl q hqy hw

/-- Every global nonnegative upper bound contracts by 29/30. -/
theorem halfSpace_contract (w : Point → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hc : ContinuousOn w {p | 0 ≤ p.2.2})
    (hb : ∀ p, 0 ≤ p.2.2 → w p ≤ L)
    (hf : ∀ p, p.2.2 = 0 → w p ≤ 0)
    (hr : ∀ p, 0 < p.2.2 → 0 < w p → SliceRegular w p)
    (hl : ∀ p, 0 < p.2.2 → 0 < w p → 0 ≤ laplacian w p)
    (p : Point) (hy : 0 ≤ p.2.2) : w p ≤ L*29/30 := by
  have hlim : Tendsto (fun t : ℝ => scaledBarrier L t p) (𝓝[>] 0) (𝓝 (L*29/30)) := by
    rw [← scaledBarrier_at_zero L p]
    exact (scaledBarrier_parameter_continuous L p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 * normSq p < 1 := by
    have hc0 : ContinuousAt (fun t : ℝ => t^2 * normSq p) 0 := by fun_prop
    have he := hc0.eventually (show ∀ᶠ z : ℝ in 𝓝 ((0:ℝ)^2*normSq p), z < 1 by
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact gt_mem_nhds (by norm_num))
    exact he.filter_mono nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [hsmall, eventually_mem_nhdsWithin] with t ht hpos
  exact halfBall_barrier_bound w L t hL hpos hc hb hf hr hl p hy ht.le

/-- Bounded upper-half-space comparison, with no assumed value at infinity.
The derivative hypotheses are required only where w is positive. -/
theorem bounded_halfSpace_nonpositive (w : Point → ℝ)
    (hc : ContinuousOn w {p | 0 ≤ p.2.2})
    (hb : ∃ B : ℝ, ∀ p, 0 ≤ p.2.2 → w p ≤ B)
    (hf : ∀ p, p.2.2 = 0 → w p ≤ 0)
    (hr : ∀ p, 0 < p.2.2 → 0 < w p → SliceRegular w p)
    (hl : ∀ p, 0 < p.2.2 → 0 < w p → 0 ≤ laplacian w p) :
    ∀ p, 0 ≤ p.2.2 → w p ≤ 0 := by
  let S : Set ℝ := {v | ∃ p : Point, 0 ≤ p.2.2 ∧ v = w p}
  have hne : S.Nonempty := ⟨w (0,0,0), (0,0,0), le_rfl, rfl⟩
  obtain ⟨B,hB⟩ := hb
  have hbd : BddAbove S := ⟨B, by rintro v ⟨p,hp,rfl⟩; exact hB p hp⟩
  let L : ℝ := max 0 (sSup S)
  have hL : 0 ≤ L := le_max_left _ _
  have hsup : ∀ p, 0 ≤ p.2.2 → w p ≤ L := by
    intro p hp
    exact (le_csSup hbd ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  have hcL := halfSpace_contract w L hL hc hsup hf hr hl
  have hs : sSup S ≤ L*29/30 := by
    apply csSup_le hne
    rintro v ⟨p,hp,rfl⟩
    exact hcL p hp
  have hLL : L ≤ L*29/30 := max_le (by positivity) hs
  have hL0 : L = 0 := by linarith
  intro p hp
  simpa only [hL0] using hsup p hp
end KWComparison651
