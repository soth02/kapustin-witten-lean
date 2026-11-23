import Seam1D422
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Job 422, part (b+): the carrier-faithful single-seam limit lemma.
The 272 carriers record `DifferentiableOn ℝ (lift k u) Slab` (differentiability ACROSS the seam), while the
401 chart data converge only on the OPEN cube `Q0box` (Carriers268.lean:39-40), i.e. off the seam.
In one dimension: each `f n` differentiable on `Ioo a b` (seam `s` included) and the derivatives uniformly
Cauchy on `Ioo a b \ {s}` (off the seam) already give a limit differentiable on all of `Ioo a b`.
No separate derivative-matching or seam-convergence hypothesis is needed. -/
noncomputable section
open Set Filter Topology

namespace KWSeam422

/-- Seam bound: a derivative bound off the seam point propagates to the seam point (mean value). -/
theorem deriv_bound_at_seam {a b s ε : ℝ} (hs : s ∈ Ioo a b) {h h' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt h (h' x) x)
    (hb : ∀ x ∈ Ioo a b, x ≠ s → |h' x| ≤ ε) : |h' s| ≤ ε := by
  have hw : HasDerivWithinAt h (h' s) (Ioi s) s := (hd s hs).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s)] at hw
  refine le_of_tendsto hw.abs ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope h h' ht.1
    (fun x hx => (hd x ⟨lt_of_lt_of_le hs.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨lt_trans hs.1 hx.1, lt_trans hx.2 ht.2⟩)
  rw [slope_def_field, ← hce]
  exact hb c ⟨lt_trans hs.1 hc.1, lt_trans hc.2 ht.2⟩ (ne_of_gt hc.1)

/-- Uniform Cauchy of the derivatives off the seam extends to the seam. -/
theorem uniformCauchy_extend_seam {a b s : ℝ} (hs : s ∈ Ioo a b) (f f' : ℕ → ℝ → ℝ)
    (hf : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (f n) (f' n x) x)
    (hc : UniformCauchySeqOn f' atTop (Ioo a b \ {s})) :
    UniformCauchySeqOn f' atTop (Ioo a b) := by
  rw [Metric.uniformCauchySeqOn_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have key : ∀ y ∈ Ioo a b, y ≠ s → |f' m y - f' n y| ≤ ε / 2 := fun y hy hys =>
    le_of_lt (by simpa [Real.dist_eq] using hN m hm n hn y ⟨hy, hys⟩)
  have hd : ∀ y ∈ Ioo a b, HasDerivAt (fun z => f m z - f n z) (f' m y - f' n y) y :=
    fun y hy => (hf m y hy).sub (hf n y hy)
  have hsb : |f' m s - f' n s| ≤ ε / 2 :=
    deriv_bound_at_seam (h := fun z => f m z - f n z) (h' := fun y => f' m y - f' n y) hs hd key
  rw [Real.dist_eq]
  by_cases hxs : x = s
  · rw [hxs]; linarith
  · linarith [key x hx hxs]

/-- **(b+) Carrier-faithful single-seam limit lemma.** -/
theorem seam_limit_offseam {a b s : ℝ} (hs : s ∈ Ioo a b) (f f' : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (f n) (f' n x) x)
    (hc : UniformCauchySeqOn f' atTop (Ioo a b \ {s}))
    (hfg : ∀ x ∈ Ioo a b, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∃ g' : ℝ → ℝ, TendstoUniformlyOn f' g' atTop (Ioo a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := by
  have hC := uniformCauchy_extend_seam hs f f' hf hc
  have hpt : ∀ x ∈ Ioo a b,
      Tendsto (fun n => f' n x) atTop (𝓝 (limUnder atTop (fun n => f' n x))) :=
    fun x hx => (hC.cauchySeq hx).tendsto_limUnder
  have hU := hC.tendstoUniformlyOn_of_tendsto hpt
  exact ⟨_, hU, fun x hx =>
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hU (Eventually.of_forall hf) hfg hx⟩

/-- Consumer form: the limit is differentiable on the whole interval, seam included. -/
theorem seam_limit_offseam_diff {a b s : ℝ} (hs : s ∈ Ioo a b) (f f' : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (f n) (f' n x) x)
    (hc : UniformCauchySeqOn f' atTop (Ioo a b \ {s}))
    (hfg : ∀ x ∈ Ioo a b, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    DifferentiableOn ℝ g (Ioo a b) := by
  obtain ⟨g', -, hg⟩ := seam_limit_offseam hs f f' g hf hc hfg
  exact fun x hx => (hg x hx).differentiableAt.differentiableWithinAt

end KWSeam422
