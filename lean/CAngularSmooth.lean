import CValueSmooth

/-! # Fourth batch: actual `L²` smoothness of the angular curve

The accepted third batch proved `ContDiff ℝ ∞ (fun r => valueRep hv r)` by currying a
`C^∞` ambient map on `ℝ × E3` into the sup norm on the compact sphere and transferring
along the pinned `ContinuousMap.toLp`.  The angular output was left open because its
Hardy block `sliceCoefficient v (polarR r u) s / u₂` is not the restriction of a `C^∞`
map on `ℝ × E3` near the equator.  This module closes the angular curve along the plan:

1. **Smooth Hardy cutoff.**  For the accepted support-separation cap `δ > 0`
   (`core_support_separation`), `hardyCutoff δ t = smoothTransition ((2t - δ)/δ) * t⁻¹`
   is `C^∞` on all of `ℝ`, equals `t⁻¹` for `t ≥ δ` and `0` for `t ≤ δ/2`.  Smoothness is
   proved locally: near any `t < δ/2` the function is eventually `0`; at any `t ≥ δ/2` it is
   a product of a smooth transition and the inverse away from zero.  The raw quotient is
   never claimed to be smooth.

2. **Smooth ambient lift** `angularAmbient v δ : ℝ × E3 → AngularValue`.  The derivative
   block is the literal ambient differential of the slice coefficient at `coords (r • x)`
   applied to `coords (r • P_x e_j)` with the ambient projected tangent
   `P_x e = e - ⟨x, e⟩ x`; on the sphere it is the accepted `angularDeriv` **by `rfl`**,
   with the accepted factor `r` and sign.  The Hardy block is
   `sliceCoefficient v (coords (r • x)) s * hardyCutoff δ (x 2)`.

3. **Equality on `Splus`, every real radius.**  For `u ∈ Splus`: if the ray point lies in
   the support then `r > 0` and `δ ≤ u₂` (`polar_support_bounds`), so the cutoff is `u₂⁻¹`;
   otherwise the coefficient vanishes at that point and both sides are `0`.  Nonpositive
   radii are covered by the upper-hemisphere support clause of `SliceCore` (the ray point
   has height `r u₂ ≤ 0`, so it is off the support); the explicit lemma
   `angularOutput_eq_zero_of_nonpos` records this on `Splus` only — no full-sphere claim.

4. **Transfer.**  `angularRep hv r = toLp (curveOf (angularAmbient v δ) r)` (a.e.
   identification against `σplus`), hence `ContDiff ℝ ∞ (fun r => angularRep hv r)` from
   the accepted `contDiff_curveOf`, and `CoreField (fun r => angularRep hv r)` from the
   accepted `angularRep_coreField_of_contDiff` with the accepted support clauses.

No hypothesis beyond `SliceCore v`.  No joint domain `G`, no `A`, no `J`, no closability,
no `AngularAdmissionSpec` or `JointAdmissionSpec` instance, no KW operator.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularSmooth

open MeasureTheory Measure Set Metric Finset Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation KWAngularCarrier KWValueCarrier KWValueSmooth
open scoped ContDiff ENNReal Topology InnerProductSpace RealInnerProductSpace

variable {v : SliceCorrection}

/-! ## 1. The smooth Hardy cutoff -/

/-- `hardyCutoff δ t = 1/t` for `t ≥ δ`, `0` for `t ≤ δ/2`, smooth in between. -/
noncomputable def hardyCutoff (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((2 * t - δ) / δ) * t⁻¹

theorem hardyCutoff_eq_inv {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : hardyCutoff δ t = t⁻¹ := by
  unfold hardyCutoff
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_div_iff₀ hδ]
  linarith

theorem hardyCutoff_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ / 2) : hardyCutoff δ t = 0 := by
  unfold hardyCutoff
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  rw [div_le_iff₀ hδ]
  linarith

/-- **The cutoff is `C^∞` on all of `ℝ`.**  Locally zero below `δ/2`; a smooth product
away from zero at and above `δ/2`. -/
theorem hardyCutoff_contDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (hardyCutoff δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < δ / 2
  · have hev : hardyCutoff δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact hardyCutoff_eq_zero hδ (le_of_lt hs)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (half_pos hδ) ht)
    have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun t : ℝ => Real.smoothTransition ((2 * t - δ) / δ)) t :=
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ)).contDiffAt
    exact h1.mul (contDiffAt_inv ℝ ht0)

/-! ## 2. The smooth ambient lift -/

/-- The ambient projected tangent `P_y x = x - ⟨y, x⟩ y`, for arbitrary `y : E3`; on the
sphere it is the accepted `projTangent`. -/
noncomputable def projTangentAmbient (y x : E3) : E3 :=
  x - (∑ i : Fin 3, y i * x i) • y

theorem projTangent_eq_ambient (u : sphere (0 : E3) 1) (x : E3) :
    projTangent u x = projTangentAmbient (u : E3) x := rfl

theorem projTangentAmbient_contDiff (e : E3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : E3 => projTangentAmbient y e) := by
  unfold projTangentAmbient
  refine contDiff_const.sub (ContDiff.smul ?_ contDiff_id)
  refine ContDiff.sum (fun i _ => ?_)
  exact (contDiff_euclidean.mp contDiff_id i).mul contDiff_const

/-- **The smooth ambient angular profile** on `ℝ × E3`, with the cutoff parameter `δ`. -/
noncomputable def angularAmbient (v : SliceCorrection) (δ : ℝ) (p : ℝ × E3) : AngularValue :=
  (WithLp.equiv 2 _).symm (Sum.elim
    (fun q : Slot × Fin 3 => fderiv ℝ (fun z => sliceCoefficient v z q.1) (coords (p.1 • p.2))
      (coords (p.1 • projTangentAmbient p.2 (EuclideanSpace.single q.2 1))))
    (fun s : Slot => sliceCoefficient v (coords (p.1 • p.2)) s * hardyCutoff δ (p.2 2)))

/-- **Derivative slots restrict to the accepted `angularDeriv`**, factor `r` and sign
literal, by `rfl`. -/
theorem angularAmbient_inl (δ r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) (j : Fin 3) :
    angularAmbient v δ (r, (u : E3)) (Sum.inl (s, j))
      = angularDeriv (fun q => sliceCoefficient v q s) u r j := rfl

theorem angularAmbient_inr (δ r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    angularAmbient v δ (r, (u : E3)) (Sum.inr s)
      = sliceCoefficient v (polarR r u) s * hardyCutoff δ ((u : E3) 2) := rfl

theorem coords_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) coords :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff

theorem rayPoint_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × E3 => coords (p.1 • p.2)) :=
  coords_contDiff.comp (contDiff_fst.smul contDiff_snd)

/-- **The ambient lift is `C^∞`** for every `δ > 0`, from `SliceCore v` alone. -/
theorem angularAmbient_contDiff (hv : SliceCore v) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (angularAmbient v δ) := by
  refine contDiff_euclidean.mpr (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · show ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × E3 =>
      fderiv ℝ (fun z => sliceCoefficient v z s) (coords (p.1 • p.2))
        (coords (p.1 • projTangentAmbient p.2 (EuclideanSpace.single j 1))))
    have hfd : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ (fun z => sliceCoefficient v z s)) :=
      (contDiff_infty_iff_fderiv.mp (sliceCoefficient_core v hv s).1).2
    have hdir : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × E3 => coords (p.1 • projTangentAmbient p.2 (EuclideanSpace.single j 1))) :=
      coords_contDiff.comp
        (contDiff_fst.smul ((projTangentAmbient_contDiff _).comp contDiff_snd))
    exact (hfd.comp rayPoint_contDiff).clm_apply hdir
  · show ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × E3 =>
      sliceCoefficient v (coords (p.1 • p.2)) s * hardyCutoff δ (p.2 2))
    have hf := (sliceCoefficient_core v hv s).1
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × E3 => p.2 2) :=
      (contDiff_euclidean.mp contDiff_id 2).comp contDiff_snd
    exact (hf.comp rayPoint_contDiff).mul ((hardyCutoff_contDiff hδ).comp h2)

/-! ## 3. Equality with the accepted output on the upper hemisphere -/

/-- **Hardy cutoff equality on `Splus`**, every real radius.  Rays meeting the support
have `r > 0` and `δ ≤ u₂` by the accepted `polar_support_bounds`; off the support the
coefficient vanishes. -/
theorem hardyQuot_eq_cutoff (hv : SliceCore v) {c d δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    (r : ℝ) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) (s : Slot) :
    sliceCoefficient v (polarR r u) s / (u : E3) 2
      = sliceCoefficient v (polarR r u) s * hardyCutoff δ ((u : E3) 2) := by
  have hu2 : 0 < (u : E3) 2 := hu
  by_cases hmem : polarR r u ∈ tsupport (sliceValue v)
  · have hh : 0 < polarR r u 2 := hv.2.2 hmem
    have hr : 0 < r := by
      have : polarR r u 2 = r * (u : E3) 2 := rfl
      rw [this] at hh
      exact pos_of_mul_pos_left hh hu2.le
    obtain ⟨_, _, hδu⟩ := polar_support_bounds v hb hr u hmem
    rw [hardyCutoff_eq_inv hδ hδu, div_eq_mul_inv]
  · have hz : polarR r u ∉ tsupport (fun z => sliceCoefficient v z s) :=
      fun h => hmem (tsupport_coefficient_subset v s h)
    rw [image_eq_zero_of_nmem_tsupport hz, zero_div, zero_mul]

/-- **Nonpositive radii on `Splus`.**  The ray point has height `r u₂ ≤ 0`, so it is off
the upper-hemisphere support and the accepted output vanishes.  Stated on `Splus` only. -/
theorem angularOutput_eq_zero_of_nonpos (hv : SliceCore v) {r : ℝ} (hr : r ≤ 0)
    {u : sphere (0 : E3) 1} (hu : u ∈ Splus) : angularOutput v r u = 0 := by
  refine angularOutput_eq_zero_of_nmem (fun hmem => ?_)
  have hh : 0 < polarR r u 2 := hv.2.2 hmem
  have hcoord : polarR r u 2 = r * (u : E3) 2 := rfl
  rw [hcoord] at hh
  have hu2 : 0 < (u : E3) 2 := hu
  nlinarith

/-- **Pointwise equality on `Splus`**, every real radius: the accepted output is the
restriction of the smooth ambient lift. -/
theorem angularOutput_eq_ambient (hv : SliceCore v) {c d δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    (r : ℝ) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) :
    angularOutput v r u = angularAmbient v δ (r, (u : E3)) := by
  refine PiLp.ext (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · rfl
  · rw [angularOutput_inr, angularAmbient_inr]
    exact hardyQuot_eq_cutoff hv hδ hb r hu s

/-! ## 4. Transfer to the carrier -/

/-- The angular curve in the sup norm, from the ambient lift. -/
noncomputable def angularCurve (hv : SliceCore v) {δ : ℝ} (hδ : 0 < δ) :
    C(ℝ, C(sphere (0 : E3) 1, AngularValue)) :=
  curveOf (angularAmbient v δ) (angularAmbient_contDiff hv hδ).continuous

theorem angularCurve_apply (hv : SliceCore v) {δ : ℝ} (hδ : 0 < δ) (r : ℝ)
    (u : sphere (0 : E3) 1) : angularCurve hv hδ r u = angularAmbient v δ (r, (u : E3)) := rfl

/-- **A.e. identification.**  The accepted `MemLp.toLp` representative is the
`ContinuousMap.toLp` image of the sup-norm curve of the lift. -/
theorem angularRep_eq_toLp (hv : SliceCore v) {c d δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2) (r : ℝ) :
    angularRep hv r
      = ContinuousMap.toLp (E := AngularValue) 2 σplus ℝ (angularCurve hv hδ r) := by
  have hmid : angularOutput v r =ᵐ[σplus] fun u => angularCurve hv hδ r u := by
    rw [σplus, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Splus]
    exact Eventually.of_forall (fun u hu =>
      (angularOutput_eq_ambient hv hδ hb r hu).trans (angularCurve_apply hv hδ r u).symm)
  exact Lp.ext ((angularRep_represents hv r).trans (hmid.trans
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σplus (angularCurve hv hδ r)).symm))

/-- **Primary consumer, smoothness clause.**  The angular curve is `C^∞` in the actual
`AngularL2`, from `SliceCore v` alone. -/
theorem angularRep_contDiff (hv : SliceCore v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => angularRep hv r) := by
  obtain ⟨c, d, δ, _, _, hδ, _, hb⟩ := core_support_separation v hv
  have h : (fun r => angularRep hv r)
      = fun r => ContinuousMap.toLp (E := AngularValue) 2 σplus ℝ (angularCurve hv hδ r) :=
    funext (angularRep_eq_toLp hv hδ hb)
  rw [h]
  exact (ContinuousMap.toLp (E := AngularValue) 2 σplus ℝ).contDiff.comp
    (contDiff_curveOf (angularAmbient_contDiff hv hδ))

/-- **`CoreField` for the angular curve**, unchanged definition, through the accepted
`angularRep_coreField_of_contDiff` and the accepted support clauses. -/
theorem angularRep_coreField (hv : SliceCore v) : CoreField (fun r => angularRep hv r) :=
  angularRep_coreField_of_contDiff hv (angularRep_contDiff hv)

end KWAngularSmooth

#print axioms KWAngularSmooth.hardyCutoff_contDiff
#print axioms KWAngularSmooth.angularAmbient_contDiff
#print axioms KWAngularSmooth.hardyQuot_eq_cutoff
#print axioms KWAngularSmooth.angularOutput_eq_ambient
#print axioms KWAngularSmooth.angularRep_eq_toLp
#print axioms KWAngularSmooth.angularRep_contDiff
#print axioms KWAngularSmooth.angularRep_coreField
