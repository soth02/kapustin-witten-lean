import Compact516
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
set_option autoImplicit false
noncomputable section
namespace KWExtract516
open Filter Set
open scoped Topology ContDiff

theorem eventual_derivative_limit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (hS : IsOpen S) (f : ℕ → E → F) (f1 : ℕ → E → E →L[ℝ] F)
    (u : E → F) (d : E → E →L[ℝ] F)
    (hlim : TendstoLocallyUniformlyOn f1 d atTop S)
    (hder : ∀ᶠ n in atTop, ∀ x ∈ S, HasFDerivAt (f n) (f1 n x) x)
    (hval : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ∀ x ∈ S, HasFDerivAt u (d x) x := by
  intro x hx
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (f := f) (f' := f1)
  · simpa only [hS.nhdsWithin_eq hx] using
      (tendstoLocallyUniformlyOn_iff_filter.mp hlim x hx)
  · exact (hder.prod_mk (hS.mem_nhds hx)).mono (fun p hp => hp.1 p.2 hp.2)
  · exact Filter.eventually_of_mem (hS.mem_nhds hx) hval

theorem c2_of_two_derivative_limits {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (hS : IsOpen S) (f : ℕ → E → F)
    (f1 : ℕ → E → E →L[ℝ] F) (f2 : ℕ → E → E →L[ℝ] (E →L[ℝ] F))
    (u : E → F) (d : E → E →L[ℝ] F) (dd : E → E →L[ℝ] (E →L[ℝ] F))
    (h1 : TendstoLocallyUniformlyOn f1 d atTop S)
    (h2 : TendstoLocallyUniformlyOn f2 dd atTop S)
    (hf1 : ∀ᶠ n in atTop, ∀ x ∈ S, HasFDerivAt (f n) (f1 n x) x)
    (hf2 : ∀ᶠ n in atTop, ∀ x ∈ S, HasFDerivAt (f1 n) (f2 n x) x)
    (hv : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hc : ContinuousOn dd S) : ContDiffOn ℝ 2 u S := by
  have hdu := eventual_derivative_limit S hS f f1 u d h1 hf1 hv
  have hdd := eventual_derivative_limit S hS f1 f2 d dd h2 hf2
    (fun x hx => h1.tendsto_at hx)
  have hd : ContDiffOn ℝ 1 d S := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (n := 0) hS.uniqueDiffOn).mpr
    exact ⟨by simp, dd, contDiffOn_zero.mpr hc,
      fun x hx => (hdd x hx).hasFDerivWithinAt⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (n := 1) hS.uniqueDiffOn).mpr
  exact ⟨by simp, d, hd, fun x hx => (hdu x hx).hasFDerivWithinAt⟩
end KWExtract516
