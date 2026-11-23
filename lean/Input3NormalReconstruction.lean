import Input3SeparatedTest
import Mathlib.Analysis.Calculus.SmoothSeries
open Set Filter Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159
open scoped Topology BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3NormalReconstruction

/-- The one-dimensional ODE for the actual (undifferenced) value and normal symbols. -/
def ModeDerivative : Prop :=
  ∀ (s : ℝ), 0 < s → s < 4 → ∀ (n : Lattice) (k l : Fin 24) (y : ℝ),
    0 < y → y < 4 → y ≠ s → HasDerivAt (fun t : ℝ => coeff 0 t s n k l)
      ((y⁻¹ : ℝ) • coeff 4 y s n k l) y

/-- Termwise normal differentiation is legitimate on any interior band separated
from the source height. The derivative bound is supplied by the actual fourth row. -/
theorem separated_of_modes (hmode : ModeDerivative) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (r : Tangent) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kernel 0 t s r k l) ((y⁻¹ : ℝ) • kernel 4 y s r k l) y := by
  let c := min (min y (4-y)) (min s (4-s)) / 2
  have hmin : 0 < min (min y (4-y)) (min s (4-s)) := lt_min (lt_min hy (by linarith))
    (lt_min hs (by linarith))
  have hc : 0 < c := half_pos hmin
  have hcy : c < y := (half_lt_self hmin).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcy' : c < 4-y := (half_lt_self hmin).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcs : c < s := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcs' : c < 4-s := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let g := |y-s| / 2
  have hg0 : 0 < |y-s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hg : 0 < g := half_pos hg0
  let U := {t : ℝ | c < t ∧ t < 4-c ∧ g < |t-s|}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const
      (continuous_id.sub continuous_const).abs))
  have hyU : y ∈ U := ⟨hcy, by linarith, half_lt_self hg0⟩
  obtain ⟨ε,hε,hU⟩ := Metric.isOpen_iff.mp ho y hyU
  obtain ⟨D,κ,_,hκ,hbound⟩ := GmOffDiagonalValues215.all_lattice_offdiag_rows215 c g hc (by linarith) hg
  let a (n : Lattice) (t : ℝ) := (1/216 : ℂ) * (ephase r n * coeff 0 t s n k l)
  let b (n : Lattice) (t : ℝ) := (t⁻¹ : ℝ) • ((1/216 : ℂ) * (ephase r n * coeff 4 t s n k l))
  let w (n : Lattice) := c⁻¹ * (‖(1/216 : ℂ)‖ * (D * Real.exp (-κ * ∑ j : Fin 3, |(n j : ℝ)|)))
  have hw : Summable w := (((GmVertical252.exp_weight_summable252 κ hκ).mul_left D).mul_left _).mul_left _
  have data (t : ℝ) (ht : t ∈ Metric.ball y ε) : 0 < t ∧ t < 4 ∧ t ≠ s := by
    obtain ⟨ht1,ht2,hg'⟩ := hU ht
    refine ⟨hc.trans ht1,by linarith,?_⟩
    exact sub_ne_zero.mp (abs_pos.mp (hg.trans hg'))
  have hd (n : Lattice) (t : ℝ) (ht : t ∈ Metric.ball y ε) : HasDerivAt (a n) (b n t) t := by
    obtain ⟨ht0,ht4,hts⟩ := data t ht
    have h := ((hmode s hs hs4 n k l t ht0 ht4 hts).const_mul (ephase r n)).const_mul (1/216 : ℂ)
    simpa [a,b,Complex.real_smul, mul_left_comm, mul_comm, mul_assoc] using h
  have hb (n : Lattice) (t : ℝ) (ht : t ∈ Metric.ball y ε) : ‖b n t‖ ≤ w n := by
    obtain ⟨ht1,ht2,ht3⟩ := hU ht
    have ht0 := hc.trans ht1
    let X := coeff 4 t s n
    have he : ‖X k l‖ ≤ GmAffineEntrySumNorm1301.N X := by
      apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (X k j)) (Finset.mem_univ l))
      exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun v _ => norm_nonneg (X j v))) (Finset.mem_univ k)
    have hN := (hbound 4 t s ht1.le ht2.le hcs.le (by linarith) ht3.le n).1
    simp only [b,w,norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0, norm_mul,phase_norm,one_mul]
    exact mul_le_mul (inv_anti₀ hc ht1.le)
      (mul_le_mul_of_nonneg_left (he.trans hN) (norm_nonneg _)) (by positivity) (by positivity)
  have hyB := Metric.mem_ball_self hε (x := y)
  have ha (t : ℝ) (ht : t ∈ Metric.ball y ε) : HasSum (fun n => a n t) (kernel 0 t s r k l) := by
    obtain ⟨ht0,ht4,hts⟩ := data t ht
    exact entry_series 0 ht0 ht4 hs hs4 hts k l r
  have hbs : HasSum (fun n => b n y) ((y⁻¹ : ℝ) • kernel 4 y s r k l) :=
    (entry_series 4 hy hy4 hs hs4 hne k l r).const_smul (y⁻¹ : ℝ)
  rw [← hbs.tsum_eq]
  apply (hasDerivAt_tsum_of_isPreconnected hw Metric.isOpen_ball
    (convex_ball y ε).isPreconnected hd hb hyB (ha y hyB).summable hyB).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds y hε] with t ht
  exact (ha t ht).tsum_eq.symm

end Input3NormalReconstruction
