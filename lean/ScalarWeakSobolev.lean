import ScalarSmoothSobolev

noncomputable section
set_option autoImplicit false
namespace KWScalarWeakSobolev
open KWTargetPerturbation KWA3CoreIBP MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

theorem l2_norms_tendsto (mu : Measure Point) (f : ℕ→Point→ℝ) (g : Point→ℝ)
    (hf : ∀n,MemLp (f n) 2 mu) (hg : MemLp g 2 mu)
    (ht : Tendsto (fun n=>eLpNorm (f n-g) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm (f n) 2 mu) atTop (𝓝 (eLpNorm g 2 mu)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr ht
  have hn := continuous_enorm.continuousAt.tendsto.comp hLp
  simpa only [Function.comp_def,Lp.enorm_toLp] using hn

/-- The actual scalar Sobolev inequality passes to a weak gradient along
one smooth sequence. No smoothness of its limiting scalar is supplied. -/
theorem scalar_weak_sobolev (f : Point→ℝ) (g : Fin 4→Point→ℝ)
    (fn : ℕ→Point→ℝ) (hfn : ∀n,ContDiff ℝ ∞ (fn n))
    (hc : ∀n,HasCompactSupport (fn n))
    (hae : ∀ᵐp, Tendsto (fun n=>fn n p) atTop (𝓝 (f p)))
    (hDn : ∀n i,MemLp (D (fn n) i) 2 volume)
    (hg : ∀i,MemLp (g i) 2 volume)
    (hDlim : ∀i,Tendsto (fun n=>eLpNorm (D (fn n) i-g i) 2 volume) atTop (𝓝 0)) :
    eLpNorm f 4 volume≤(sobolevC:ℝ≥0∞)*(∑i : Fin 4,eLpNorm (g i) 2 volume) := by
  have hi (i : Fin 4) := l2_norms_tendsto volume (fun n=>D (fn n) i) (g i)
    (fun n=>hDn n i) (hg i) (hDlim i)
  have hsum : Tendsto (fun n=>∑i : Fin 4,eLpNorm (D (fn n) i) 2 volume) atTop
      (𝓝 (∑i : Fin 4,eLpNorm (g i) 2 volume)) :=
    tendsto_finset_sum Finset.univ (fun i _=>hi i)
  have hright := ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.coe_ne_top (r:=sobolevC)))
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n=>(hfn n).continuous.aestronglyMeasurable) f hae (p:=4)
  apply hfatou.trans
  exact (liminf_le_liminf (Eventually.of_forall fun n=>scalar_smooth_sobolev (fn n) (hfn n) (hc n))).trans_eq hright.liminf_eq

end KWScalarWeakSobolev
