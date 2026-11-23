import Seam523
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace KWGT231MinA
theorem second_deriv_nonneg {g : ℝ → ℝ} {s : ℝ}
    (hg : ContDiffAt ℝ 2 g s) (hm : IsLocalMin g s) :
    0 ≤ deriv (deriv g) s := by
  have hd : ContDiffAt ℝ 1 (deriv g) s :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  by_contra hn
  have hn' : deriv (deriv g) s < 0 := lt_of_not_ge hn
  have he : ∀ᶠ y in 𝓝[>] s, slope (deriv g) s y < 0 :=
    (hd.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.limsup_slope_le'
      (by simp) hn'
  have he' : ∀ᶠ y in 𝓝 s, s < y → slope (deriv g) s y < 0 :=
    eventually_nhdsWithin_iff.mp he
  have hall := (he'.and (hg.eventually (by norm_num))).and hm
  rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, hh⟩
  have hnear : ∀ y ∈ Icc s (s+r/2), dist y s < r := by
    intro y hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  have hc : ContinuousOn g (Icc s (s+r/2)) := by
    intro y hy
    exact ((hh (hnear y hy)).1.2.continuousAt).continuousWithinAt
  have ha : StrictAntiOn g (Icc s (s+r/2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (by
      intro y hy
      rw [interior_Icc] at hy
      have hsl := (hh (hnear y ⟨hy.1.le,hy.2.le⟩)).1.1 hy.1
      rw [slope_def_field, hm.deriv_eq_zero, sub_zero] at hsl
      have hn := (div_lt_iff₀ (sub_pos.mpr hy.1)).mp hsl
      simpa using hn)
  have hlt := ha (by simp; linarith : s ∈ Icc s (s+r/2))
    (by simp; linarith : s+r/2 ∈ Icc s (s+r/2)) (by linarith)
  have hle := (hh (hnear (s+r/2) (by simp; linarith))).2
  exact (not_lt_of_ge hle) hlt
end KWGT231MinA
