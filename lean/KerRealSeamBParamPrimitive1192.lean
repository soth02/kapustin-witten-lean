import KerRealPlanarDbarAssembly1179
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# J10 seam (b) U5 residual: the f-free parametric primitive is C^∞ on the half space (1192)

`ParamPrimitiveSmooth1192` restates verbatim `KerRealSeamBLemma1Reduction1189.ParamPrimitiveSmooth1189`
(1189 src :43-48) and `seamB_paramPrimitiveSmooth1192` proves it.

Route (changed mechanism of the card):
* `hasFDerivAt_integral1192`: for `G : E × ℝ → F` of class C^1 on all of `E × ℝ`, the fixed-interval integral
  `x ↦ ∫ t in a..b, G (x, t)` has derivative `∫ t in a..b, (fderiv G (x, t)).comp inl` (differentiation under the
  integral sign, `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`, constant bound from compactness of
  `closedBall x₀ 1 ×ˢ uIcc a b`).
* `contDiff_integral1192`: by induction on the order `n : ℕ` (all target spaces `F : Type` at once), the fixed-interval
  integral of a globally C^∞ `G` is `C^n`; hence C^∞.
* `contDiff_varPrimitive1192`: the variable upper limit, by the substitution `s = (z 2 - y1) t + y1` to `[0, 1]`.
* `seamB_paramPrimitiveSmooth1192`: localisation.  At `z₀ ∈ spatialH`, with `c = min y1 (z₀ 2) / 2`, the globally C^∞
  field `χ • H` (`χ` a smooth height cutoff equal to `0` below `c/2` and `1` above `c`) agrees with `H` on every
  segment from `y1` to `z 2` for `z` near `z₀`.
This module does NOT import the 1189 reduction or the 1183 contract.
-/

set_option autoImplicit false

namespace KerRealSeamBParamPrimitive1192

open MeasureTheory Set Filter Topology

/-- Verbatim restatement of `KerRealSeamBLemma1Reduction1189.ParamPrimitiveSmooth1189` (1189 src :43-48). -/
def ParamPrimitiveSmooth1192 : Prop :=
  ∀ (H : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue) (y1 : ℝ), 0 < y1 →
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) H KWA3SliceCore.spatialH →
    ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun z : KWA3StaticSlices.SpatialPoint => ∫ s in y1..z 2, H (KWSequential713.liftHeight z s))
      KWA3SliceCore.spatialH

section Engine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Differentiation under the integral sign over a fixed compact interval, for a globally C^1 integrand. -/
theorem hasFDerivAt_integral1192 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E × ℝ → F) (hG : ContDiff ℝ 1 G) (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x => ∫ t in a..b, G (x, t))
      (∫ t in a..b, (fderiv ℝ G (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have hGc : Continuous G := hG.continuous
  have hGd : Differentiable ℝ G := hG.differentiable le_rfl
  have hG'c : Continuous (fun p : E × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    (hG.continuous_fderiv le_rfl).clm_comp continuous_const
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG'c.continuousOn
  have hslice : ∀ x : E, Continuous (fun t : ℝ => G (x, t)) := fun x =>
    hGc.comp (continuous_const.prodMk continuous_id)
  have hslice' : ∀ x : E,
      Continuous (fun t : ℝ => (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) := fun x =>
    hG'c.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x t => G (x, t))
    (F' := fun x t => (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (bound := fun _ => C) (ε := 1) zero_lt_one ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun x => (hslice x).aestronglyMeasurable)
  · exact (hslice x₀).intervalIntegrable a b
  · exact (hslice' x₀).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    exact hC (x, t) (Set.mk_mem_prod (Metric.ball_subset_closedBall hx) (Set.uIoc_subset_uIcc ht))
  · exact continuous_const.intervalIntegrable a b
  · refine Filter.Eventually.of_forall (fun t _ x _ => ?_)
    exact (hGd (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

/-- C^n of a fixed-interval parametric integral of a globally C^∞ integrand, by induction on `n`. -/
theorem contDiff_integral1192 (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E × ℝ → F),
      ContDiff ℝ (↑(⊤ : ℕ∞)) G → ∀ a b : ℝ, ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ t in a..b, G (x, t)) := by
  induction n with
  | zero =>
    intro F _ _ G hG a b
    have hG1 : ContDiff ℝ 1 G := by simpa using contDiff_infty.1 hG 1
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 (fun x₀ => ?_))
    exact (hasFDerivAt_integral1192 G hG1 a b x₀).continuousAt
  | succ n ih =>
    intro F _ _ G hG a b
    have hG1 : ContDiff ℝ 1 G := by simpa using contDiff_infty.1 hG 1
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast, contDiff_succ_iff_fderiv]
    have hfd : fderiv ℝ (fun x => ∫ t in a..b, G (x, t)) =
        fun x₀ => ∫ t in a..b, (fderiv ℝ G (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
      funext x₀
      exact (hasFDerivAt_integral1192 G hG1 a b x₀).fderiv
    refine ⟨fun x₀ => (hasFDerivAt_integral1192 G hG1 a b x₀).differentiableAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    rw [hfd]
    have hG' : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun p : E × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      (contDiff_infty_iff_fderiv.1 hG).2.clm_comp contDiff_const
    exact ih (fun p : E × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)) hG' a b

/-- C^∞ of a fixed-interval parametric integral of a globally C^∞ integrand. -/
theorem contDiff_integral_top1192 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E × ℝ → F) (hG : ContDiff ℝ (↑(⊤ : ℕ∞)) G) (a b : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∫ t in a..b, G (x, t)) :=
  contDiff_infty.2 (fun n => contDiff_integral1192 n G hG a b)

end Engine

/-- `(u, v) ↦ liftHeight u v = ![u 0, u 1, v]` is C^∞ along C^∞ maps. -/
theorem liftHeight_contDiff1192 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → KWA3StaticSlices.SpatialPoint) (v : X → ℝ)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => KWSequential713.liftHeight (u x) (v x)) := by
  refine contDiff_pi.2 (fun i => ?_)
  fin_cases i
  · simpa [KWSequential713.liftHeight, Function.comp_def] using (contDiff_apply ℝ ℝ (0 : Fin 3)).comp hu
  · simpa [KWSequential713.liftHeight, Function.comp_def] using (contDiff_apply ℝ ℝ (1 : Fin 3)).comp hu
  · simpa [KWSequential713.liftHeight] using hv

/-- The variable-upper-limit primitive of a globally C^∞ field is C^∞ (substitution to `[0, 1]`). -/
theorem contDiff_varPrimitive1192
    (Ht : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue)
    (hHt : ContDiff ℝ (↑(⊤ : ℕ∞)) Ht) (y1 : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : KWA3StaticSlices.SpatialPoint => ∫ s in y1..z 2, Ht (KWSequential713.liftHeight z s)) := by
  have key : ∀ z : KWA3StaticSlices.SpatialPoint,
      ∫ s in y1..z 2, Ht (KWSequential713.liftHeight z s) =
        (z 2 - y1) • ∫ t in (0 : ℝ)..1, Ht (KWSequential713.liftHeight z ((z 2 - y1) * t + y1)) := by
    intro z
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun s => Ht (KWSequential713.liftHeight z s)) (z 2 - y1) y1
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
    exact h.symm
  have hfun : (fun z : KWA3StaticSlices.SpatialPoint => ∫ s in y1..z 2, Ht (KWSequential713.liftHeight z s)) =
      fun z => (z 2 - y1) • ∫ t in (0 : ℝ)..1, Ht (KWSequential713.liftHeight z ((z 2 - y1) * t + y1)) :=
    funext key
  rw [hfun]
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : KWA3StaticSlices.SpatialPoint => z 2) :=
    contDiff_apply ℝ ℝ (2 : Fin 3)
  have hG : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : KWA3StaticSlices.SpatialPoint × ℝ =>
      Ht (KWSequential713.liftHeight p.1 ((p.1 2 - y1) * p.2 + y1))) := by
    refine hHt.comp (liftHeight_contDiff1192 (fun p : KWA3StaticSlices.SpatialPoint × ℝ => p.1)
      (fun p => (p.1 2 - y1) * p.2 + y1) contDiff_fst ?_)
    exact (((h2.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add contDiff_const
  exact (h2.sub contDiff_const).smul (contDiff_integral_top1192 _ hG 0 1)

/-- The card's target: `ParamPrimitiveSmooth1189`, restated as `ParamPrimitiveSmooth1192`, holds. -/
theorem seamB_paramPrimitiveSmooth1192 : ParamPrimitiveSmooth1192 := by
  intro H y1 hy1 hH z₀ hz₀
  have hz₀2 : 0 < z₀ 2 := hz₀
  apply ContDiffAt.contDiffWithinAt
  set c : ℝ := min y1 (z₀ 2) / 2 with hc
  have hmin : 0 < min y1 (z₀ 2) := lt_min hy1 hz₀2
  have hcpos : 0 < c := by rw [hc]; positivity
  have hcy1 : c < y1 := by
    have := min_le_left y1 (z₀ 2); rw [hc]; linarith
  have hcz : c < z₀ 2 := by
    have := min_le_right y1 (z₀ 2); rw [hc]; linarith
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : KWA3StaticSlices.SpatialPoint => z 2) :=
    contDiff_apply ℝ ℝ (2 : Fin 3)
  have hcont2 : Continuous (fun z : KWA3StaticSlices.SpatialPoint => z 2) := continuous_apply 2
  -- the cutoff
  let χ : KWA3StaticSlices.SpatialPoint → ℝ := fun z => Real.smoothTransition ((z 2 - c / 2) / (c / 2))
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ :=
    Real.smoothTransition.contDiff.comp ((h2.sub contDiff_const).div_const (c / 2))
  let Ht : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue := fun z => χ z • H z
  have hOpen : IsOpen KWA3SliceCore.spatialH := isOpen_lt continuous_const hcont2
  have hHt : ContDiff ℝ (↑(⊤ : ℕ∞)) Ht := by
    refine contDiff_iff_contDiffAt.2 (fun w => ?_)
    by_cases hw : 0 < w 2
    · have hHw : ContDiffAt ℝ (↑(⊤ : ℕ∞)) H w := hH.contDiffAt (hOpen.mem_nhds hw)
      exact hχ.contDiffAt.smul hHw
    · have hw' : w 2 < c / 2 := by
        have : w 2 ≤ 0 := not_lt.1 hw
        linarith
      have hnb : {z : KWA3StaticSlices.SpatialPoint | z 2 < c / 2} ∈ 𝓝 w :=
        (isOpen_lt hcont2 continuous_const).mem_nhds hw'
      have hev : Ht =ᶠ[𝓝 w] fun _ => (0 : KWSequential713.PairValue) := by
        filter_upwards [hnb] with z hz
        have hz' : z 2 < c / 2 := hz
        have hle : (z 2 - c / 2) / (c / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have h0 : χ z = 0 := Real.smoothTransition.zero_of_nonpos hle
        show χ z • H z = 0
        rw [h0, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hT := contDiff_varPrimitive1192 Ht hHt y1
  have hnb0 : {z : KWA3StaticSlices.SpatialPoint | c < z 2} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const hcont2).mem_nhds hcz
  have hEq : (fun z : KWA3StaticSlices.SpatialPoint => ∫ s in y1..z 2, H (KWSequential713.liftHeight z s)) =ᶠ[𝓝 z₀]
      (fun z : KWA3StaticSlices.SpatialPoint => ∫ s in y1..z 2, Ht (KWSequential713.liftHeight z s)) := by
    filter_upwards [hnb0] with z hz
    have hz' : c < z 2 := hz
    apply intervalIntegral.integral_congr
    intro s hs
    have hs1 : c ≤ s := by
      rcases Set.mem_uIcc.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    have hlift : (KWSequential713.liftHeight z s) 2 = s := rfl
    have hχ1 : χ (KWSequential713.liftHeight z s) = 1 := by
      show Real.smoothTransition (((KWSequential713.liftHeight z s) 2 - c / 2) / (c / 2)) = 1
      apply Real.smoothTransition.one_of_one_le
      rw [hlift, le_div_iff₀ (by linarith)]
      linarith
    show H (KWSequential713.liftHeight z s) = χ (KWSequential713.liftHeight z s) • H (KWSequential713.liftHeight z s)
    rw [hχ1, one_smul]
  exact hT.contDiffAt.congr_of_eventuallyEq hEq

end KerRealSeamBParamPrimitive1192
