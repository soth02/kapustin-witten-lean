import CValueCarrier

/-! # Third batch: actual `L²` smoothness of the value curve and its radial derivative

The accepted second batch closed the support clauses of `CoreField` for
`r ↦ valueRep hv r` and left the smoothness clause (`ContDiff` in the `L²(σplus)` norm)
as a hypothesis.  This module closes it, with no new smoothness or dominated-
differentiation assumption, along the short route named in the plan:

1. **Currying into the sup norm.**  For any `C^∞` map `g : ℝ × E3 → F` the curve
   `r ↦ (u ↦ g (r, u))` into `C(sphere, F)` (sup norm, sphere compact) is `C^∞`.  This
   is proved from scratch: one uniform first-order remainder on a compact set (mean
   value inequality plus Heine–Cantor) gives `HasDerivAt` with derivative the curried
   `r`-partial `fderiv ℝ g p (1, 0)`, and that partial is again `C^∞` on `ℝ × E3`, so
   the argument iterates over every finite order.

2. **Transfer along `ContinuousMap.toLp`.**  `ContinuousMap.toLp 2 σplus ℝ` is the
   pinned Mathlib continuous linear map `C(sphere, ValueVec) →L ValueL2`.  The curried
   value profile `(r, x) ↦ (s ↦ sliceCoefficient v (coords (r • x)) s)` is `C^∞` on the
   ambient `ℝ × E3` because each slice coefficient is (from `SliceCore`), so
   `valueRep hv r = toLp (valueCurve hv r)` (a.e. identification with the accepted
   `MemLp.toLp` representative) and `r ↦ valueRep hv r` is `C^∞` into `ValueL2`.

3. **The literal radial derivative.**  `deriv (fun t => valueRep hv t) r` is
   `toLp` of the curried partial, whose `s`-coordinate is the honest derivative
   `deriv (fun t => sliceCoefficient v (polarR t u) s) r`, i.e. the accepted
   `radialDeriv`; hence, for every `r`, the physical profile `radialOutput v r` is in
   `L²(σplus)` and

       (fun u => deriv (fun t => valueRep hv t) r u) =ᵐ[σplus] radialOutput v r.

   The value-side instance of the accepted `RadialDerivativeMatch` (with
   `J = id : ValueL2 →L ValueL2`, `w = valueRep hv`) follows.  This is **not** a joint
   operator: no domain `G`, no `A`, and no closability statement is made.

4. **`CoreField`** for `fun r => valueRep hv r`, with the unchanged definition, through
   the accepted `valueRep_coreField_of_contDiff` and the accepted support theorems.

The angular curve is not treated here: `angularOutput` carries the Hardy quotient
`sliceCoefficient (polarR r u) s / u₂`, which is not the restriction of a `C^∞` map on
`ℝ × E3` near the equator, so item 1 does not apply verbatim; the exact remaining lemma
is recorded in RESULT.md.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWValueSmooth

open MeasureTheory Measure Set Metric Finset Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation KWAngularCarrier KWValueCarrier
open scoped ContDiff ENNReal Topology InnerProductSpace RealInnerProductSpace

variable {v : SliceCorrection}

/-! ## 1. Currying a smooth ambient map into the sup norm on the compact sphere -/

section Curry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The curve `r ↦ (u ↦ g (r, u))` in `C(sphere, F)`, as a continuous map of `r`.
Marked `noncomputable` explicitly so the compiler emits no specialization constants. -/
noncomputable def curveOf (g : ℝ × E3 → F) (hg : Continuous g) :
    C(ℝ, C(sphere (0 : E3) 1, F)) :=
  ContinuousMap.curry ⟨fun p : ℝ × sphere (0 : E3) 1 => g (p.1, (p.2 : E3)),
    hg.comp (by fun_prop)⟩

omit [NormedSpace ℝ F] in
@[simp] theorem curveOf_apply (g : ℝ × E3 → F) (hg : Continuous g) (r : ℝ)
    (u : sphere (0 : E3) 1) : curveOf g hg r u = g (r, (u : E3)) := rfl

/-- The `r`-partial of an ambient map: the differential applied to `(1, 0)`. -/
def rpartial (g : ℝ × E3 → F) (p : ℝ × E3) : F := fderiv ℝ g p ((1 : ℝ), (0 : E3))

theorem rpartial_contDiff {g : ℝ × E3 → F} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (rpartial g) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const

/-- Along the line `t ↦ (t, y)` the ambient map has derivative the `r`-partial. -/
theorem hasDerivAt_slice {g : ℝ × E3 → F} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (t : ℝ)
    (y : E3) : HasDerivAt (fun t : ℝ => g (t, y)) (rpartial g (t, y)) t := by
  have h := (hg.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  exact h

/-- **Uniform first-order remainder.**  The curried curve is differentiable in the sup
norm, with derivative the curried `r`-partial.  Mean value inequality on the segment,
uniform continuity of the partial on `[x-1,x+1] × sphere`. -/
theorem hasDerivAt_curveOf (g : ℝ × E3 → F) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (x : ℝ) :
    HasDerivAt (fun r => curveOf g hg.continuous r)
      (curveOf (rpartial g) (rpartial_contDiff hg).continuous x) x := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound (fun ε hε => ?_)
  have hK : IsCompact ((Icc (x - 1) (x + 1)) ×ˢ (sphere (0 : E3) 1)) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  have hUC := hK.uniformContinuousOn_of_continuous
    (rpartial_contDiff hg).continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hδ'⟩ := hUC ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ one_pos, fun x' hx' => ?_⟩
  rw [Real.dist_eq] at hx'
  have hx1 : |x' - x| < 1 := lt_of_lt_of_le hx' (min_le_right _ _)
  have hxδ : |x' - x| < δ := lt_of_lt_of_le hx' (min_le_left _ _)
  show ‖curveOf g hg.continuous x' - curveOf g hg.continuous x
      - (x' - x) • curveOf (rpartial g) (rpartial_contDiff hg).continuous x‖
    ≤ ε * ‖x' - x‖
  refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun u => ?_)
  have hpt : (curveOf g hg.continuous x' - curveOf g hg.continuous x
      - (x' - x) • curveOf (rpartial g) (rpartial_contDiff hg).continuous x) u
      = g (x', (u : E3)) - g (x, (u : E3)) - (x' - x) • rpartial g (x, (u : E3)) := by
    rfl
  rw [hpt]
  have hψ : ∀ t ∈ uIcc x x', HasDerivWithinAt
      (fun t : ℝ => g (t, (u : E3)) - t • rpartial g (x, (u : E3)))
      (rpartial g (t, (u : E3)) - rpartial g (x, (u : E3))) (uIcc x x') t := by
    intro t _
    have h1 := hasDerivAt_slice hg t (u : E3)
    have h2 : HasDerivAt (fun t : ℝ => t • rpartial g (x, (u : E3)))
        (rpartial g (x, (u : E3))) t := by
      simpa using (hasDerivAt_id t).smul_const (rpartial g (x, (u : E3)))
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ t ∈ uIcc x x',
      ‖rpartial g (t, (u : E3)) - rpartial g (x, (u : E3))‖ ≤ ε := by
    intro t ht
    have htx : |t - x| ≤ |x' - x| := by
      have hb := le_abs_self (x' - x)
      have hb' := neg_abs_le (x' - x)
      have hb0 := abs_nonneg (x' - x)
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_sub_le_iff] <;> constructor <;> linarith
    have ht1 := abs_sub_le_iff.mp (htx.trans hx1.le)
    have hmem_t : (t, (u : E3)) ∈ (Icc (x - 1) (x + 1)) ×ˢ (sphere (0 : E3) 1) :=
      ⟨⟨by linarith [ht1.2], by linarith [ht1.1]⟩, u.2⟩
    have hmem_x : (x, (u : E3)) ∈ (Icc (x - 1) (x + 1)) ×ˢ (sphere (0 : E3) 1) :=
      ⟨⟨by linarith, by linarith⟩, u.2⟩
    have hd : dist (t, (u : E3)) (x, (u : E3)) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt (lt_of_le_of_lt htx hxδ) hδ
    have := hδ' _ hmem_t _ hmem_x hd
    rw [dist_eq_norm] at this
    exact this.le
  have hmvt := (convex_uIcc x x').norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbound
    left_mem_uIcc right_mem_uIcc
  calc ‖g (x', (u : E3)) - g (x, (u : E3)) - (x' - x) • rpartial g (x, (u : E3))‖
      = ‖(g (x', (u : E3)) - x' • rpartial g (x, (u : E3)))
          - (g (x, (u : E3)) - x • rpartial g (x, (u : E3)))‖ := by
        rw [sub_smul]; congr 1; abel
    _ ≤ ε * ‖x' - x‖ := hmvt

/-- Every finite order, by iterating the previous derivative formula. -/
theorem contDiff_curveOf_nat (n : ℕ) : ∀ (g : ℝ × E3 → F) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g),
    ContDiff ℝ n (fun r => curveOf g hg.continuous r) := by
  induction n with
  | zero =>
    intro g hg
    have hc := (curveOf g hg.continuous).continuous
    exact_mod_cast contDiff_zero.mpr hc
  | succ n ih =>
    intro g hg
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r => (hasDerivAt_curveOf g hg r).differentiableAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have hd : deriv (fun r => curveOf g hg.continuous r)
        = fun r => curveOf (rpartial g) (rpartial_contDiff hg).continuous r :=
      funext fun r => (hasDerivAt_curveOf g hg r).deriv
    rw [hd]
    exact ih (rpartial g) (rpartial_contDiff hg)

/-- **Smooth currying into the sup norm on the compact sphere.** -/
theorem contDiff_curveOf {g : ℝ × E3 → F} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => curveOf g hg.continuous r) :=
  contDiff_infty.mpr fun n => contDiff_curveOf_nat n g hg

end Curry

/-! ## 2. The value curve is the `toLp` image of a smooth sup-norm curve -/

/-- The ambient value profile on `ℝ × E3`; on `ℝ × sphere` it is `valueOutput`. -/
def valueAmbient (v : SliceCorrection) (p : ℝ × E3) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => sliceCoefficient v (coords (p.1 • p.2)) s)

@[simp] theorem valueAmbient_apply (p : ℝ × E3) (s : Slot) :
    valueAmbient v p s = sliceCoefficient v (coords (p.1 • p.2)) s := rfl

theorem valueOutput_eq_ambient (r : ℝ) (u : sphere (0 : E3) 1) :
    valueOutput v r u = valueAmbient v (r, (u : E3)) := rfl

/-- The ambient profile is `C^∞` because each slice coefficient is (`SliceCore`). -/
theorem valueAmbient_contDiff (hv : SliceCore v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (valueAmbient v) := by
  refine contDiff_euclidean.mpr (fun s => ?_)
  have hf := (sliceCoefficient_core v hv s).1
  have hco : ContDiff ℝ (∞ : WithTop ℕ∞) coords := by
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff
  exact hf.comp (hco.comp (contDiff_fst.smul contDiff_snd))

/-- The value curve in the sup norm. -/
def valueCurve (hv : SliceCore v) : C(ℝ, C(sphere (0 : E3) 1, ValueVec)) :=
  curveOf (valueAmbient v) (valueAmbient_contDiff hv).continuous

@[simp] theorem valueCurve_apply (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueCurve hv r u = valueOutput v r u := rfl

/-- **A.e. identification.**  The accepted `MemLp.toLp` representative is the
`ContinuousMap.toLp` image of the sup-norm curve. -/
theorem valueRep_eq_toLp (hv : SliceCore v) (r : ℝ) :
    valueRep hv r = ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ (valueCurve hv r) :=
  Lp.ext ((valueRep_represents hv r).trans
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σplus (valueCurve hv r)).symm)

/-- **Primary consumer, smoothness clause.**  The value curve is `C^∞` in `ValueL2`. -/
theorem valueRep_contDiff (hv : SliceCore v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => valueRep hv r) := by
  have h : (fun r => valueRep hv r)
      = fun r => ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ (valueCurve hv r) :=
    funext (valueRep_eq_toLp hv)
  rw [h]
  exact (ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ).contDiff.comp
    (contDiff_curveOf (valueAmbient_contDiff hv))

/-- **`CoreField` for the value curve**, unchanged definition, no hypothesis beyond
`SliceCore v`. -/
theorem valueRep_coreField (hv : SliceCore v) : CoreField (fun r => valueRep hv r) :=
  valueRep_coreField_of_contDiff hv (valueRep_contDiff hv)

/-! ## 3. The radial derivative is the literal `radialOutput` -/

/-- The sup-norm curve of the `r`-partial of the ambient value profile. -/
def valueDerivCurve (hv : SliceCore v) : C(ℝ, C(sphere (0 : E3) 1, ValueVec)) :=
  curveOf (rpartial (valueAmbient v)) (rpartial_contDiff (valueAmbient_contDiff hv)).continuous

theorem valueDerivCurve_apply (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueDerivCurve hv r u = rpartial (valueAmbient v) (r, (u : E3)) := rfl

/-- The value curve has an actual `L²` derivative at every radius. -/
theorem hasDerivAt_valueRep (hv : SliceCore v) (r : ℝ) :
    HasDerivAt (fun t => valueRep hv t)
      (ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ (valueDerivCurve hv r)) r := by
  have h := (ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_curveOf (valueAmbient v) (valueAmbient_contDiff hv) r)
  have hfun : (fun t => valueRep hv t)
      = ⇑(ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ)
        ∘ (fun t => curveOf (valueAmbient v) (valueAmbient_contDiff hv).continuous t) :=
    funext (valueRep_eq_toLp hv)
  rw [hfun]
  exact h

theorem deriv_valueRep (hv : SliceCore v) (r : ℝ) :
    deriv (fun t => valueRep hv t) r
      = ContinuousMap.toLp (E := ValueVec) 2 σplus ℝ (valueDerivCurve hv r) :=
  (hasDerivAt_valueRep hv r).deriv

/-- **Pointwise identification with the accepted physical profile.**  The `s`-coordinate
of the curried partial is the honest derivative of `t ↦ sliceCoefficient v (polarR t u) s`,
which is `radialDeriv` by definition.  Sign and normalization are literal. -/
theorem valueDerivCurve_eq_radialOutput (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueDerivCurve hv r u = radialOutput v r u := by
  refine PiLp.ext (fun s => ?_)
  have h1 := hasDerivAt_slice (valueAmbient_contDiff hv) r (u : E3)
  have h2 : HasDerivAt (⇑(EuclideanSpace.proj s) ∘ fun t : ℝ => valueAmbient v (t, (u : E3)))
      (EuclideanSpace.proj s (rpartial (valueAmbient v) (r, (u : E3)))) r :=
    (EuclideanSpace.proj s).hasFDerivAt.comp_hasDerivAt r h1
  have key : deriv (fun t : ℝ => sliceCoefficient v (polarR t u) s) r
      = rpartial (valueAmbient v) (r, (u : E3)) s := by
    exact h2.deriv
  simp only [valueDerivCurve_apply, radialOutput_apply, radialDeriv, key, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]

/-- **L² admission of the physical radial profile**, at every radius. -/
theorem radialOutput_memLp (hv : SliceCore v) (r : ℝ) : MemLp (radialOutput v r) 2 σplus :=
  (Lp.memLp _).ae_eq ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σplus (valueDerivCurve hv r)).trans
    (Eventually.of_forall (valueDerivCurve_eq_radialOutput hv r)))

/-- **The radial-derivative identity**, a.e. on `Splus`, for every real radius. -/
theorem deriv_valueRep_ae (hv : SliceCore v) (r : ℝ) :
    (fun u => deriv (fun t => valueRep hv t) r u) =ᵐ[σplus] radialOutput v r := by
  rw [deriv_valueRep hv r]
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σplus (valueDerivCurve hv r)).trans
    (Eventually.of_forall (valueDerivCurve_eq_radialOutput hv r))

/-- The actual `L²` derivative representative of the physical profile. -/
def radialRep (hv : SliceCore v) (r : ℝ) : ValueL2 :=
  (radialOutput_memLp hv r).toLp (radialOutput v r)

theorem deriv_valueRep_eq_radialRep (hv : SliceCore v) (r : ℝ) :
    deriv (fun t => valueRep hv t) r = radialRep hv r :=
  Lp.ext ((deriv_valueRep_ae hv r).trans (radialOutput_memLp hv r).coeFn_toLp.symm)

/-- The value-side instance of the accepted `RadialDerivativeMatch`: `J = id` on the
value carrier, `w = valueRep hv`.  This is the value equation only; it constructs no
joint domain, no angular map and no closed operator. -/
theorem valueRep_radialDerivativeMatch (hv : SliceCore v) :
    RadialDerivativeMatch (ContinuousLinearMap.id ℝ ValueL2) (fun r => valueRep hv r) v :=
  fun r _ => deriv_valueRep_ae hv r

end KWValueSmooth

#print axioms KWValueSmooth.hasDerivAt_curveOf
#print axioms KWValueSmooth.contDiff_curveOf
#print axioms KWValueSmooth.valueRep_eq_toLp
#print axioms KWValueSmooth.valueRep_contDiff
#print axioms KWValueSmooth.valueRep_coreField
#print axioms KWValueSmooth.radialOutput_memLp
#print axioms KWValueSmooth.deriv_valueRep_ae
#print axioms KWValueSmooth.valueRep_radialDerivativeMatch
