import KWPoissonLocalGain
import KWPoissonMollifierKernel

noncomputable section
open Set Filter Metric MeasureTheory KWCoordinateLaplacian KWRLap453 KWScalarBox
open scoped Topology ContDiff
namespace KWExistentialSource

local instance : (volume : Measure Point).IsAddHaarMeasure := KWPoissonMollification.volume_haar

private theorem supported {φ v : Point → ℝ} (hc : HasCompactSupport φ)
    (hv : ContinuousOn v (tsupport φ)) (hz : ∀ p ∉ tsupport φ, v p = 0) : Integrable v := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp (hv.integrableOn_compact hc)
  intro p hp
  by_contra hn
  exact hp (hz p hn)

/-- On the physical volume, a positive normalized test in any strict sign
neighborhood distinguishes the continuous weak right sides pointwise. -/
theorem source_le {O : Set Point} (ho : IsOpen O) {u g h : Point → ℝ}
    (hu : ContinuousOn u O) (hg : ContinuousOn g O) (hh : ContinuousOn h O)
    (wg : KWPoisson.WeakOn O u g) (wh : KWPoisson.WeakOn O u h) :
    ∀ p ∈ O, g p ≤ h p := by
  intro p hp
  by_contra! bad
  let d := (g p - h p)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ O ∧ d < g x - h x :=
    Eventually.and (show ∀ᶠ x in 𝓝 p, x ∈ O from ho.mem_nhds hp)
      (((hg.sub hh).continuousAt (ho.mem_nhds hp)).eventually
        (lt_mem_nhds (show d < g p - h p by dsimp [d]; linarith)))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let b : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let k := b.normed (volume : Measure Point)
  have hk : ContDiff ℝ 2 k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hs : tsupport k ⊆ ball p r := by
    rw [show tsupport k = closedBall p b.rOut from b.tsupport_normed_eq]
    exact closedBall_subset_ball (by change r/2 < r; linarith)
  have hsO : tsupport k ⊆ O := fun x hx => (hball (hs hx)).1
  have iv {v : Point → ℝ} (hv : ContinuousOn v O) : Integrable (fun x => v x * k x) :=
    supported hc ((hv.mono hsO).mul hk.continuous.continuousOn)
      (fun x hx => by simp [image_eq_zero_of_nmem_tsupport hx])
  have iu : Integrable (fun x => u x * classicalLap k x) :=
    supported hc ((hu.mono hsO).mul (lap_cont hk).continuousOn)
      (fun x hx => by simp [lap_zero_off hx])
  have a := wg k hk hc hsO
  have b' := wh k hk hc hsO
  rw [integral_sub iu (iv hg),sub_eq_zero] at a
  rw [integral_sub iu (iv hh),sub_eq_zero] at b'
  have lower (x : Point) : d * k x ≤ g x * k x - h x * k x := by
    rw [← sub_mul]
    by_cases hx : x ∈ tsupport k
    · exact mul_le_mul_of_nonneg_right (hball (hs hx)).2.le (b.nonneg_normed x)
    · simp [image_eq_zero_of_nmem_tsupport hx]
  have z := integral_mono (b.integrable_normed.const_mul d) ((iv hg).sub (iv hh)) lower
  change (∫ x, d*b.normed volume x) ≤ ∫ x,g x*k x-h x*k x at z
  rw [integral_const_mul,b.integral_normed,mul_one,integral_sub (iv hg) (iv hh),← a,← b',sub_self] at z
  linarith

theorem local_strong {O : Set Point} (ho : IsOpen O) {u g : Point → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hg : ContinuousOn g O) (hw : KWPoisson.WeakOn O u g) :
    EqOn (classicalLap u) g O := by
  have green : KWPoisson.WeakOn O u (classicalLap u) := by
    intro φ hφ hc hs
    simpa only [mul_comm (classicalLap u _) (φ _)] using
      green_zero (K := O) (by simpa only [ho.interior_eq] using hu) hφ hc
        (by simpa only [ho.interior_eq] using hs)
  have hl := KWPoisson.lap_cont_on ho hu
  exact fun p hp => le_antisymm (source_le ho hu.continuousOn hl hg green hw p hp)
    (source_le ho hu.continuousOn hg hl hw green p hp)

end KWExistentialSource
