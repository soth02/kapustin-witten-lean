import Transport172
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection

set_option autoImplicit false
noncomputable section
open KWP7Ball459 Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KWPoissonMassOne293

/-! Local re-proof of the halfball-161 weak maximum principle (Attainment161, Maximum161,
LapRules161, Weak161 bodies), so that this module does not import halfball `First161`. -/

theorem positive_max_attained
    (U : Set Space) (hU : IsOpen U) (c : Space) (a : ℝ)
    (hbound : U ⊆ Metric.closedBall c a)
    (f : Space → ℝ) (hf : ContinuousOn f U)
    (hboundary : ∀ x ∈ closure U \ U, ∀ e : ℝ, 0 < e →
      ∀ᶠ y in 𝓝[U] x, f y < e)
    (z : Space) (hz : z ∈ U) (hpos : 0 < f z) :
    ∃ x ∈ U, 0 < f x ∧ IsLocalMax f x := by
  let S : Set Space := {x | x ∈ U ∧ f z ≤ f x}
  have hSU : S ⊆ U := fun x hx => hx.1
  have hclU : closure S ⊆ U := by
    intro x hx
    by_contra hnot
    haveI : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hb := (hboundary x ⟨closure_mono hSU hx, hnot⟩ (f z) hpos).filter_mono
      (nhdsWithin_mono x hSU)
    have hm : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
    obtain ⟨y, hy, hlt⟩ := (hm.and hb).exists
    exact (not_lt_of_ge hy.2) hlt
  have hclS : closure S ⊆ S := by
    intro x hx
    haveI : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    refine ⟨hclU hx, ?_⟩
    apply isClosed_Ici.mem_of_tendsto ((hf x (hclU hx)).mono hSU)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hy.2
  have hcS : IsCompact (closure S) :=
    (isCompact_closedBall c a).of_isClosed_subset isClosed_closure
      (closure_minimal (hSU.trans hbound) Metric.isClosed_closedBall)
  obtain ⟨x, hx, hmax⟩ := hcS.exists_isMaxOn
    ⟨z, subset_closure ⟨hz, le_rfl⟩⟩ (hf.mono hclU)
  have hfx : f z ≤ f x := (hclS hx).2
  have hmU : IsMaxOn f U x := by
    intro y hy
    by_cases hfy : f z ≤ f y
    · exact hmax (subset_closure ⟨hy, hfy⟩)
    · exact (le_of_not_ge hfy).trans hfx
  exact ⟨x, hclU hx, hpos.trans_le hfx, hmU.isLocalMax (hU.mem_nhds (hclU hx))⟩

/-- Verbatim copy of `KWLocalMaximumSecond.second_nonpositive`
(outputs/full-kw-project/formal/LocalMaximumSecond.lean), so no non-Mathlib module beyond Ball459 and the
Poisson trees is imported. -/
theorem second_nonpositive (f g : ℝ → ℝ) (a d : ℝ)
    (hmax : IsLocalMax f a)
    (hlocal : ∀ᶠ t in 𝓝 a, HasDerivAt f (g t) t)
    (hg : HasDerivAt g d a) : d ≤ 0 := by
  have hga : g a = 0 := hmax.hasDerivAt_eq_zero hlocal.self_of_nhds
  by_contra hn
  have hd : 0 < d := lt_of_not_ge hn
  have hs : ∀ᶠ t in 𝓝[≠] a, 0 < slope g a t :=
    (hasDerivAt_iff_tendsto_slope.mp hg).eventually (isOpen_Ioi.mem_nhds hd)
  have hs' : ∀ᶠ t in 𝓝 a, t ≠ a → 0 < slope g a t := by
    simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hs
  have hall : ∀ᶠ t in 𝓝 a,
      HasDerivAt f (g t) t ∧ f t ≤ f a ∧ (t ≠ a → 0 < slope g a t) :=
    hlocal.and (hmax.and hs')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let b := a+ε/2
  have hab : a < b := by dsimp [b]; linarith
  have hdist : ∀ t ∈ Icc a b, dist t a < ε := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [b] at ht
    linarith [ht.2]
  have hfc : ContinuousOn f (Icc a b) := by
    intro t ht
    exact (hball (hdist t ht)).1.continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hab hfc
    (fun t ht => (hball (hdist t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).1)
  have hcp := (hball (hdist c ⟨le_of_lt hc.1, le_of_lt hc.2⟩)).2.2 (ne_of_gt hc.1)
  rw [slope_def_field, hga, sub_zero] at hcp
  have hgc : 0 < g c := (div_pos_iff_of_pos_right (sub_pos.mpr hc.1)).mp hcp
  have hfb : f b ≤ f a := (hball (hdist b ⟨le_of_lt hab, le_rfl⟩)).2.1
  have hfpos : 0 < (f b-f a)/(b-a) := he ▸ hgc
  have hnum : 0 < f b-f a := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hfpos
  linarith

theorem lap_nonpos_at_max (f : Space → ℝ) (X : Space)
    (hf : ContDiffAt ℝ 2 f X) (hm : IsLocalMax f X) : lap f X ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  let V := axis i
  let line : ℝ → Space := fun t => X + t • V
  have hl (t : ℝ) : HasDerivAt line V t := by
    simpa [line] using ((hasDerivAt_id t).smul_const V).const_add X
  have hzero : line 0 = X := by simp [line]
  have hmax : IsLocalMax (fun t => f (line t)) 0 := by
    have hm' : IsLocalMax f (line 0) := by rwa [hzero]
    exact hm'.comp_continuous ((hl 0).continuousAt)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (line t) :=
    (hl 0).continuousAt.eventually (by rw [hzero]; exact hf.eventually (by norm_num))
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f (line t))
      ((fderiv ℝ f (line t)) V) t := by
    filter_upwards [he] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hdf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) X) (line 0) := by
    rw [hzero]
    exact hdf.hasFDerivAt
  have hd := (hdf'.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const 0 V)
  have hd' : HasDerivAt (fun t => fderiv ℝ f (line t) V)
      ((fderiv ℝ (fderiv ℝ f) X) V V) 0 := by
    simpa only [hzero, Function.comp_apply, ContinuousLinearMap.map_zero, zero_add, add_zero] using hd
  exact second_nonpositive _ _ 0 _ hmax hlocal hd'

theorem second_differentiable {f : Space → ℝ} {X : Space}
    (hf : ContDiffAt ℝ 2 f X) : DifferentiableAt ℝ (fderiv ℝ f) X :=
  (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl

theorem lap_add {f g : Space → ℝ} {X : Space}
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    lap (fun Z => f Z + g Z) X = lap f X + lap g X := by
  have he : fderiv ℝ (fun Z => f Z + g Z) =ᶠ[𝓝 X]
      (fun Z => fderiv ℝ f Z + fderiv ℝ g Z) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with Z hZ kZ
    exact fderiv_add (hZ.differentiableAt (by norm_num)) (kZ.differentiableAt (by norm_num))
  unfold lap
  rw [he.fderiv_eq, fderiv_add (second_differentiable hf) (second_differentiable hg)]
  simp only [ContinuousLinearMap.add_apply, Finset.sum_add_distrib]

theorem lap_smul (b : ℝ) {f : Space → ℝ} {X : Space}
    (hf : ContDiffAt ℝ 2 f X) :
    lap (fun Z => b * f Z) X = b * lap f X := by
  have he : fderiv ℝ (fun Z => b * f Z) =ᶠ[𝓝 X]
      (fun Z => b • fderiv ℝ f Z) := by
    filter_upwards [hf.eventually (by norm_num)] with Z hZ
    exact (hZ.differentiableAt (by norm_num)).hasFDerivAt.const_smul b |>.fderiv
  unfold lap
  rw [he.fderiv_eq, (second_differentiable hf).hasFDerivAt.const_smul b |>.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem lap_sub_const (f : Space → ℝ) (b : ℝ) (X : Space) :
    lap (fun Z => f Z-b) X = lap f X := by
  have he : fderiv ℝ (fun Z => f Z-b) = fderiv ℝ f := by
    funext Z
    exact fderiv_sub_const b
  simp only [lap, he]

theorem normsq_deriv (c X : Space) :
    fderiv ℝ (fun Z : Space => ‖Z-c‖^2) X = (2 : ℝ) • (innerSL ℝ (X-c) : Space →L[ℝ] ℝ) := by
  simpa [two_smul] using ((hasFDerivAt_id X).sub_const c).norm_sq.fderiv

theorem lap_normsq (c X : Space) : lap (fun Z : Space => ‖Z-c‖^2) X = 6 := by
  have he : fderiv ℝ (fun Z : Space => ‖Z-c‖^2) =
      (fun Z => (2 : ℝ) • (innerSL ℝ (Z-c) : Space →L[ℝ] ℝ)) :=
    funext (normsq_deriv c)
  have hlin : HasFDerivAt (fun Z : Space => (innerSL ℝ (Z-c) : Space →L[ℝ] ℝ))
      (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ) X := by
    convert (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).hasFDerivAt.comp X
      ((hasFDerivAt_id X).sub_const c) using 1
  unfold lap
  rw [he, (hlin.const_smul (2 : ℝ)).fderiv]
  norm_num [innerSL_apply, axis, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply]

theorem weak_compare
    (U : Set Space) (hU : IsOpen U) (c : Space) (a : ℝ) (ha : 0 < a)
    (hbound : ∀ X ∈ U, ‖X-c‖ < a)
    (f : Space → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hsign : ∀ X ∈ U, 0 < f X → 0 ≤ lap f X)
    (hboundary : ∀ x ∈ closure U \ U, ∀ e : ℝ, 0 < e →
      ∀ᶠ y in 𝓝[U] x, f y < e) : ∀ X ∈ U, f X ≤ 0 := by
  intro z hz
  by_contra hnot
  have hpos : 0 < f z := lt_of_not_ge hnot
  let delta := f z / (2*(a^2+1))
  have hden : 0 < 2*(a^2+1) := by positivity
  have hd : 0 < delta := div_pos hpos hden
  have hdelta : delta * (2*(a^2+1)) = f z := div_mul_cancel₀ _ hden.ne'
  let g : Space → ℝ := fun Z => f Z + delta*(‖Z-c‖^2-a^2)
  have hgf : ∀ X ∈ U, g X ≤ f X := by
    intro X hX
    have hr := hbound X hX
    have hr0 := norm_nonneg (X-c)
    have hs : ‖X-c‖^2-a^2 ≤ 0 := by nlinarith
    have := mul_nonpos_of_nonneg_of_nonpos hd.le hs
    dsimp [g]
    linarith
  have hgz : 0 < g z := by
    have hn : 0 ≤ delta * ‖z-c‖^2 := mul_nonneg hd.le (sq_nonneg _)
    dsimp [g]
    nlinarith
  have hg : ContDiffOn ℝ 2 g U := by
    exact hf.add (contDiffOn_const.mul
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn.sub contDiffOn_const))
  have hb : ∀ x ∈ closure U \ U, ∀ e : ℝ, 0 < e →
      ∀ᶠ y in 𝓝[U] x, g y < e := by
    intro x hx e he
    filter_upwards [hboundary x hx e he, self_mem_nhdsWithin] with y hy hyU
    exact (hgf y hyU).trans_lt hy
  have hball : U ⊆ Metric.closedBall c a := by
    intro X hX
    simpa only [Metric.mem_closedBall, dist_eq_norm] using (hbound X hX).le
  obtain ⟨X,hX,hgX,hm⟩ := positive_max_attained U hU c a hball g hg.continuousOn hb z hz hgz
  have hfX : ContDiffAt ℝ 2 f X := (hf X hX).contDiffAt (hU.mem_nhds hX)
  have hqX : ContDiffAt ℝ 2 (fun Z : Space => ‖Z-c‖^2-a^2) X :=
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have hl : lap g X = lap f X + delta*6 := by
    dsimp [g]
    rw [lap_add hfX (contDiffAt_const.mul hqX), lap_smul delta hqX,
      lap_sub_const, lap_normsq]
  have hle := lap_nonpos_at_max g X ((hg X hX).contDiffAt (hU.mem_nhds hX)) hm
  have hge := hsign X hX (hgX.trans_le (hgf X hX))
  rw [hl] at hle
  linarith

/-! The mass and its radial symmetry. -/

open PoissonC161

/-- The literal area-integral mass of f405-scope-289 CONTRACT 3.2. -/
abbrev Mf : E → ℝ := fun x : E => ∫ w : S, areaKernel x w ∂area

theorem mass_radial (x y : E) (h : ‖x‖ = ‖y‖) : Mf y = Mf x := by
  have hL := Submodule.reflection_sub h
  have := PoissonMass172.mass_transport (Submodule.reflection (ℝ ∙ (x - y))ᗮ) x
  simp only [Mf]
  rw [← this, hL]

/-- U2: mass one on the open unit ball from C2 regularity and harmonicity. -/
theorem mass_one_of_harmonic
    (hC2 : ContDiffOn ℝ 2 (fun x : PoissonC161.E => ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area)
      (Metric.ball (0 : PoissonC161.E) 1))
    (hHarm : ∀ x ∈ Metric.ball (0 : PoissonC161.E) 1,
      KWP7Ball459.lap (fun x => ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area) x = 0)
    (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area = 1 := by
  change Mf x = 1
  rw [← PoissonC161.area_mass_center]
  change Mf x = Mf 0
  rcases (norm_nonneg x).eq_or_lt with h0 | hr
  · rw [norm_eq_zero.mp h0.symm]
  set r := ‖x‖ with hrdef
  have hsub : Metric.ball (0 : E) r ⊆ Metric.ball 0 1 := Metric.ball_subset_ball hx.le
  have hU : IsOpen (Metric.ball (0 : E) r) := Metric.isOpen_ball
  have hbd : ∀ X ∈ Metric.ball (0 : E) r, ‖X - 0‖ < r := by
    intro X hX
    simpa [Metric.mem_ball, dist_eq_norm] using hX
  have hz : (0 : E) ∈ Metric.ball (0 : E) r := Metric.mem_ball_self hr
  -- boundary points of `ball 0 r` lie on `sphere 0 r`, inside the open unit ball
  have hedge : ∀ y ∈ closure (Metric.ball (0 : E) r) \ Metric.ball 0 r,
      ‖y‖ = r ∧ ContinuousAt Mf y := by
    intro y hy
    rw [closure_ball (0 : E) hr.ne'] at hy
    have h1 : ‖y‖ ≤ r := by simpa using hy.1
    have h2 : ¬ ‖y‖ < r := by simpa using hy.2
    have hy1 : y ∈ Metric.ball (0 : E) 1 := by simpa using (h1.trans_lt hx)
    exact ⟨le_antisymm h1 (le_of_not_gt h2),
      (hC2.continuousOn y hy1).continuousAt (Metric.isOpen_ball.mem_nhds hy1)⟩
  have hbound_of : ∀ s : ℝ, ∀ y ∈ closure (Metric.ball (0 : E) r) \ Metric.ball 0 r,
      ∀ e : ℝ, 0 < e → ∀ᶠ z in 𝓝[Metric.ball (0 : E) r] y, s * (Mf z - Mf x) < e := by
    intro s y hy e he
    obtain ⟨hyr, hc⟩ := hedge y hy
    have hval : s * (Mf y - Mf x) = 0 := by
      rw [mass_radial x y (by rw [hyr])]; ring
    have ht : Tendsto (fun z => s * (Mf z - Mf x)) (𝓝 y) (𝓝 (s * (Mf y - Mf x))) :=
      (hc.sub continuousAt_const).const_mul s
    rw [hval] at ht
    exact nhdsWithin_le_nhds ((tendsto_order.1 ht).2 e he)
  have hcd : ∀ s : ℝ, ContDiffOn ℝ 2 (fun z => s * (Mf z - Mf x)) (Metric.ball (0 : E) r) :=
    fun s => contDiffOn_const.mul ((hC2.mono hsub).sub contDiffOn_const)
  have hlap : ∀ s : ℝ, ∀ X ∈ Metric.ball (0 : E) r, lap (fun z => s * (Mf z - Mf x)) X = 0 := by
    intro s X hX
    have hX1 := hsub hX
    have hcX : ContDiffAt ℝ 2 (fun z => Mf z - Mf x) X :=
      ((hC2.mono hsub).sub contDiffOn_const X hX).contDiffAt (hU.mem_nhds hX)
    rw [lap_smul s hcX, lap_sub_const]
    have := hHarm X hX1
    simp only [Mf] at this ⊢
    rw [this, mul_zero]
  have key : ∀ s : ℝ, s * (Mf 0 - Mf x) ≤ 0 := by
    intro s
    exact weak_compare _ hU 0 r hr hbd _ (hcd s)
      (fun X hX _ => (hlap s X hX).ge) (hbound_of s) 0 hz
  have h1 := key 1
  have h2 := key (-1)
  linarith

/-- Positive control: the centre instance. -/
theorem mass_one_center
    (hC2 : ContDiffOn ℝ 2 (fun x : PoissonC161.E => ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area)
      (Metric.ball (0 : PoissonC161.E) 1))
    (hHarm : ∀ x ∈ Metric.ball (0 : PoissonC161.E) 1,
      KWP7Ball459.lap (fun x => ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area) x = 0) :
    ∫ w : PoissonC161.S, PoissonC161.areaKernel 0 w ∂PoissonC161.area = 1 :=
  mass_one_of_harmonic hC2 hHarm 0 (by simp)

end KWPoissonMassOne293
