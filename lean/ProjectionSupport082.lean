/-
Packet 082, lane B: the SUPPORT clauses of the frozen projected slice corrections.

Both actual projected corrections `KWProjection082.projectedR082 vR vI` and
`KWProjection082.projectedI082 vR vI` have COMPACT topological support, contained in the
open upper half space `KWA3SliceCore.spatialH = {z | 0 < z 2}`, whenever the two input
corrections satisfy `SliceCore`.

The route is the orbit saturation.  Let `K` be the union of the two input topological
supports: compact, and inside `spatialH`.  If the whole rotation orbit `{rot070 φ z | φ}`
over the integration window `[0, 2π]` misses `K`, the integrand of the frozen average
`P082` vanishes identically in `φ`, so the integral is the integral of the zero function and
`P082 f z = 0`; hence every slot of the projected value vanishes at `z`.  Therefore the
(pointwise) support of the projected `sliceValue` sits inside the saturation

  `saturate082 K = (fun p => rot070 (-p.1) p.2) '' (Set.Icc 0 (2π) ×ˢ K)`,

which is the continuous image of a compact set, hence compact, hence CLOSED; a closed
superset of the pointwise support contains its closure, which is the topological support.
Compactness of `tsupport` then follows from `IsCompact.of_isClosed_subset`.  Finally
`rot070` fixes the third coordinate, so the saturation of a subset of `spatialH` is again
inside `spatialH`.

Nothing here is assumed: `P082 f z = 0` off the saturation is PROVED, not hypothesised.
-/
import ProjectionData082

set_option autoImplicit false

noncomputable section

namespace KWSupport082

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWProjection082
open scoped ContDiff

/-! ## 1. The orbit saturation of a spatial set. -/

/-- The saturation of `K` under the inverse rotations used by the frozen average: the set of
points whose forward orbit over the integration window `[0, 2π]` can meet `K`. -/
noncomputable def saturate082 (K : Set SpatialPoint) : Set SpatialPoint :=
  (fun p : ℝ × SpatialPoint => KWActual070.rot070 (-p.1) p.2) ''
    (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ K)

/-- The inverse rotation is jointly continuous in the angle and the point. -/
theorem continuous_rotNeg082 :
    Continuous (fun p : ℝ × SpatialPoint => KWActual070.rot070 (-p.1) p.2) := by
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · show Continuous fun p : ℝ × SpatialPoint =>
      Real.cos (-p.1) * p.2 0 - Real.sin (-p.1) * p.2 1
    exact ((Real.continuous_cos.comp continuous_fst.neg).mul
        ((continuous_apply (0 : Fin 3)).comp continuous_snd)).sub
      ((Real.continuous_sin.comp continuous_fst.neg).mul
        ((continuous_apply (1 : Fin 3)).comp continuous_snd))
  · show Continuous fun p : ℝ × SpatialPoint =>
      Real.sin (-p.1) * p.2 0 + Real.cos (-p.1) * p.2 1
    exact ((Real.continuous_sin.comp continuous_fst.neg).mul
        ((continuous_apply (0 : Fin 3)).comp continuous_snd)).add
      ((Real.continuous_cos.comp continuous_fst.neg).mul
        ((continuous_apply (1 : Fin 3)).comp continuous_snd))
  · show Continuous fun p : ℝ × SpatialPoint => p.2 2
    exact (continuous_apply (2 : Fin 3)).comp continuous_snd

theorem isCompact_saturate082 {K : Set SpatialPoint} (hK : IsCompact K) :
    IsCompact (saturate082 K) :=
  (isCompact_Icc.prod hK).image continuous_rotNeg082

theorem saturate_subset_spatialH082 {K : Set SpatialPoint} (hK : K ⊆ spatialH) :
    saturate082 K ⊆ spatialH := by
  rintro z ⟨⟨φ, k⟩, hp, rfl⟩
  have hk : k ∈ K := hp.2
  have hpos : (0 : ℝ) < k 2 := hK hk
  show (0 : ℝ) < KWActual070.rot070 (-φ) k 2
  rw [KWActual070.rot070_two]
  exact hpos

/-- If `z` is outside the saturation of `K`, then the whole orbit of `z` over the
integration window misses `K`. -/
theorem orbit_notMem082 {K : Set SpatialPoint} {z : SpatialPoint}
    (hz : z ∉ saturate082 K) {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    KWActual070.rot070 φ z ∉ K := by
  intro hmem
  refine hz ⟨(φ, KWActual070.rot070 φ z), ⟨hφ, hmem⟩, ?_⟩
  exact KWProjectionConsumer081.rot070_inv081 φ z

/-! ## 2. The frozen average of a field that vanishes on the orbit. -/

/-- The charge-one phase action kills the zero vector.  Proved from the accepted complex
linearity law of `Xi066`, not assumed. -/
theorem xi_zero_vector082 (a : ℝ) : KWPole066.Xi066 a (0 : Fin 24 → ℂ) = 0 := by
  have h := KWProjectionConsumer081.xi_complex_linear081_restated a 1 (0 : Fin 24 → ℂ) 0
  simp only [one_smul, smul_zero, add_zero, zero_add] at h
  have h2 : KWPole066.Xi066 a (0 : Fin 24 → ℂ) + KWPole066.Xi066 a (0 : Fin 24 → ℂ)
      = KWPole066.Xi066 a (0 : Fin 24 → ℂ) + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

/-- **The vanishing of the frozen average.**  If the integrand's field argument vanishes at
every rotated point of the integration window, the frozen normalised orbit average is zero.
This is an interval-integral congruence to the zero function, then `integral_zero`. -/
theorem P082_eq_zero082 (f : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (h : ∀ φ : ℝ, φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → f (KWActual070.rot070 φ z) = 0) :
    KWProjection082.P082 f z = 0 := by
  have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z)))
      = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : Fin 24 → ℂ) := by
    refine intervalIntegral.integral_congr ?_
    intro φ hφ
    show KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z)) = 0
    rw [h φ hφ, xi_zero_vector082]
  simp only [KWProjection082.P082]
  rw [hcongr, intervalIntegral.integral_zero, smul_zero]

/-! ## 3. The complexified input vanishes off the union of the two input supports. -/

theorem coeff_zero_of_nmem082 (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) (s : Slot) :
    sliceCoefficient v z s = 0 := by
  have h0 : sliceValue v z = 0 := image_eq_zero_of_nmem_tsupport hz
  have h1 : v.1 z = 0 := congrArg Prod.fst h0
  have h2 : v.2 z = 0 := congrArg Prod.snd h0
  by_cases hs : s.1 = 0
  · simp [sliceCoefficient, hs, h1]
  · simp [sliceCoefficient, hs, h2]

theorem complexAt_zero082 (vR vI : SliceCorrection) (w : SpatialPoint)
    (hw : w ∉ tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) :
    KWActual070.complexAt070 vR vI w = 0 := by
  have hR : w ∉ tsupport (sliceValue vR) := fun h => hw (Or.inl h)
  have hI : w ∉ tsupport (sliceValue vI) := fun h => hw (Or.inr h)
  funext j
  simp [KWActual070.complexAt070, coeff_zero_of_nmem082 vR w hR,
    coeff_zero_of_nmem082 vI w hI]

theorem P082_zero_off082 (vR vI : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI))) :
    KWProjection082.P082 (KWActual070.complexAt070 vR vI) z = 0 := by
  refine P082_eq_zero082 _ z (fun φ hφ => ?_)
  have hφ' : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rwa [Set.uIcc_of_le Real.two_pi_pos.le] at hφ
  exact complexAt_zero082 vR vI _ (orbit_notMem082 hz hφ')

/-! ## 4. A zero 24-slot value gives a zero slice value, in both parts. -/

theorem sliceValue_sliceR_zero082 (G : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (h : G z = 0) : sliceValue (KWProjectionConsumer081.sliceR081 G) z = 0 := by
  have h1 : (KWProjectionConsumer081.unpackR081 (G z)).1 = 0 := by
    funext i k; simp [KWProjectionConsumer081.unpackR081, h]
  have h2 : (KWProjectionConsumer081.unpackR081 (G z)).2 = 0 := by
    funext i k; simp [KWProjectionConsumer081.unpackR081, h]
  show ((KWProjectionConsumer081.unpackR081 (G z)).1,
        (KWProjectionConsumer081.unpackR081 (G z)).2) = 0
  rw [h1, h2]
  rfl

theorem sliceValue_sliceI_zero082 (G : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (h : G z = 0) : sliceValue (KWProjectionConsumer081.sliceI081 G) z = 0 := by
  have h1 : (KWProjectionConsumer081.unpackI081 (G z)).1 = 0 := by
    funext i k; simp [KWProjectionConsumer081.unpackI081, h]
  have h2 : (KWProjectionConsumer081.unpackI081 (G z)).2 = 0 := by
    funext i k; simp [KWProjectionConsumer081.unpackI081, h]
  show ((KWProjectionConsumer081.unpackI081 (G z)).1,
        (KWProjectionConsumer081.unpackI081 (G z)).2) = 0
  rw [h1, h2]
  rfl

/-! ## 5. The two support theorems. -/

/-- **Lane B, real part.**  The projected real slice correction has compact topological
support inside the open upper half space. -/
theorem projectedR_support082 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) :
    HasCompactSupport (sliceValue (KWProjection082.projectedR082 vR vI)) ∧
      tsupport (sliceValue (KWProjection082.projectedR082 vR vI)) ⊆ spatialH := by
  have hcR : IsCompact (tsupport (sliceValue vR)) := hR.2.1
  have hcI : IsCompact (tsupport (sliceValue vI)) := hI.2.1
  have hKc : IsCompact (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) := hcR.union hcI
  have hKh : tsupport (sliceValue vR) ∪ tsupport (sliceValue vI) ⊆ spatialH :=
    Set.union_subset hR.2.2 hI.2.2
  have hSc : IsCompact (saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI))) :=
    isCompact_saturate082 hKc
  have hsub : Function.support (sliceValue (KWProjection082.projectedR082 vR vI))
      ⊆ saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) := by
    intro z hz
    by_contra hnot
    exact hz (sliceValue_sliceR_zero082 _ z (P082_zero_off082 vR vI z hnot))
  have hts : tsupport (sliceValue (KWProjection082.projectedR082 vR vI))
      ⊆ saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) :=
    closure_minimal hsub hSc.isClosed
  refine ⟨hSc.of_isClosed_subset isClosed_closure hts, hts.trans ?_⟩
  exact saturate_subset_spatialH082 hKh

/-- **Lane B, imaginary part.**  The projected imaginary slice correction has compact
topological support inside the open upper half space. -/
theorem projectedI_support082 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) :
    HasCompactSupport (sliceValue (KWProjection082.projectedI082 vR vI)) ∧
      tsupport (sliceValue (KWProjection082.projectedI082 vR vI)) ⊆ spatialH := by
  have hcR : IsCompact (tsupport (sliceValue vR)) := hR.2.1
  have hcI : IsCompact (tsupport (sliceValue vI)) := hI.2.1
  have hKc : IsCompact (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) := hcR.union hcI
  have hKh : tsupport (sliceValue vR) ∪ tsupport (sliceValue vI) ⊆ spatialH :=
    Set.union_subset hR.2.2 hI.2.2
  have hSc : IsCompact (saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI))) :=
    isCompact_saturate082 hKc
  have hsub : Function.support (sliceValue (KWProjection082.projectedI082 vR vI))
      ⊆ saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) := by
    intro z hz
    by_contra hnot
    exact hz (sliceValue_sliceI_zero082 _ z (P082_zero_off082 vR vI z hnot))
  have hts : tsupport (sliceValue (KWProjection082.projectedI082 vR vI))
      ⊆ saturate082 (tsupport (sliceValue vR) ∪ tsupport (sliceValue vI)) :=
    closure_minimal hsub hSc.isClosed
  refine ⟨hSc.of_isClosed_subset isClosed_closure hts, hts.trans ?_⟩
  exact saturate_subset_spatialH082 hKh

end KWSupport082
