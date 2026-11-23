import CAngularNullLimitSlots
import CoreShellIBP
import ShellLimitTools

/-! # Ninth batch, capstone: the actual core-pair null limit

For `CorePair (f n) (a n)`, `f n → 0` in `ValueL2` and `a n → aInf` in `AngularL2`, we prove
`aInf = 0` with only these three hypotheses.  Route (all steps Lean-checked):

1. For each `n` the witnesses `v_n, R_n > 0` give the smooth compactly supported shell
   `F_n = coreShell v_n R_n s`; its coordinate derivative is volume-a.e. the sum of the radial
   `η₀'` lift of `u_j · coreProfile` and the `η₀/ρ` derivative lift of the `(s,j)` slot of
   `angularOutput` (`spatialCoordDeriv_coreShell_ae_eq`, equator null by `volume_height_zero`).
2. Against an independently fixed smooth compactly supported test `ψ`, integration by parts on the
   full product Lebesgue volume (`coreShell_integration_by_parts`) and the full-volume/restricted
   bridges turn this into an identity between `L²(spatialMeasure)` inner products
   (`pairing_identity`), where every factor is an actual accepted `Lp` element.
3. Both value-side pairings tend to `0` (`valSlot s (f n) → 0`, bounded direction coordinate,
   `norm_liftGenLp`, `norm_sq_liftV₀`) and the derivative-side pairing tends to the pairing of
   `liftD₀ (derivSlot s j aInf)` (`tendsto_liftDLp`), so the latter vanishes for every test
   (`pairing_limit`).
4. Test separation on the restricted measure (`ae_eq_zero_of_integral_smooth_mul_eq_zero`) gives
   `liftD₀ (derivSlot s j aInf) = 0`; the accepted norm identity with `cD η₀ > 0` gives
   `derivSlot s j aInf = 0`, i.e. the derivative slot vanishes a.e.
5. The accepted Hardy reduction `corePair_null_limit_of_derivSlots_ae_zero` closes the capstone.

No `hderiv`, common cutoff, fixed sampling radius, closability assumption, distributional supplier
or background existence premise is consumed. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularNullLimit

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWAngularCoreShell
open KWAngularCoreUnique KWRegularityImports
open scoped ENNReal ContDiff Classical

variable {v : SliceCorrection}

/-! ## 1. Test functions as `L²(spatialMeasure)` elements -/

/-- A smooth compactly supported test as an element of `L²(spatialMeasure)`. -/
noncomputable def testLp {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  (memLp_two_spatialMeasure_of_smooth hψ hψc).toLp _

theorem testLp_ae_eq {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    (testLp hψ hψc : SpatialPoint → ℝ) =ᵐ[KWA3SliceMeasure.spatialMeasure] ψ :=
  MemLp.coeFn_toLp _

theorem memLp_two_spatialCoordDeriv_of_smooth {ψ : SpatialPoint → ℝ}
    (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin 3) :
    MemLp (fun q => spatialCoordDeriv ψ q j) 2 KWA3SliceMeasure.spatialMeasure := by
  rw [spatialMeasure_eq]
  exact ((continuous_spatialCoordDeriv hψ j).memLp_of_hasCompactSupport
    (hasCompactSupport_spatialCoordDeriv hψ hψc j)).restrict spatialH

/-- The `j`-th coordinate derivative of the test as an element of `L²(spatialMeasure)`. -/
noncomputable def testDerivLp {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (j : Fin 3) : Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  (memLp_two_spatialCoordDeriv_of_smooth hψ hψc j).toLp _

theorem testDerivLp_ae_eq {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (j : Fin 3) :
    (testDerivLp hψ hψc j : SpatialPoint → ℝ) =ᵐ[KWA3SliceMeasure.spatialMeasure]
      fun q => spatialCoordDeriv ψ q j :=
  MemLp.coeFn_toLp _

/-! ## 2. The per-core pairing identity (integration by parts in `L²` form) -/

/-- **Pairing identity for one actual core.**  Radial `η₀'` term plus derivative-lift term, paired
against the test, equals minus the value lift paired against the test's coordinate derivative. -/
theorem pairing_identity (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3)
    {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (@inner ℝ _ _ (liftGenLp deriv_η₀_measurable cVE_deriv_η₀_lt_top (dirMulLp j (coreProfileLp hv R s))) (testLp hψ hψc))
      + (@inner ℝ _ _ (liftD₀ (derivSlot s j (angularRep hv R))) (testLp hψ hψc))
      = - (@inner ℝ _ _ (liftV₀ (coreProfileLp hv R s)) (testDerivLp hψ hψc j)) := by
  have hXa := liftGenLp_dirMul_coreProfile_ae_eq deriv_η₀_measurable cVE_deriv_η₀_lt_top hv R s j
  have hYa := liftD₀_derivSlot_angularRep_ae_eq hv R s j
  have hΨa := testLp_ae_eq hψ hψc
  have hΨ'a := testDerivLp_ae_eq hψ hψc j
  -- step 1: the left side as one restricted integral of the pointwise sum against `ψ`
  have e1 : (@inner ℝ _ _ (liftGenLp deriv_η₀_measurable cVE_deriv_η₀_lt_top (dirMulLp j (coreProfileLp hv R s))) (testLp hψ hψc)) + (@inner ℝ _ _ (liftD₀ (derivSlot s j (angularRep hv R))) (testLp hψ hψc))
      = ∫ q, (liftGen (deriv η₀) (radialProfile v R s j) q
          + liftGen (fun r => η₀ r / r) (derivProfile v R s j) q) * ψ q ∂KWA3SliceMeasure.spatialMeasure := by
    rw [inner_eq_integral_mul, inner_eq_integral_mul,
      ← integral_add (integrable_mul_of_Lp _ _) (integrable_mul_of_Lp _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hXa, hYa, hΨa] with q h1 h2 h3
    rw [h1, h2, h3, liftD]
    ring
  -- step 2: the same over the full volume (both lifts vanish off `spatialH`)
  have e2 : ∫ q, (liftGen (deriv η₀) (radialProfile v R s j) q
          + liftGen (fun r => η₀ r / r) (derivProfile v R s j) q) * ψ q ∂KWA3SliceMeasure.spatialMeasure
      = ∫ q, (liftGen (deriv η₀) (radialProfile v R s j) q
          + liftGen (fun r => η₀ r / r) (derivProfile v R s j) q) * ψ q ∂(volume : Measure SpatialPoint) :=
    (integral_liftPair_mul _ _ _ _ ψ).symm
  -- step 3: the pointwise sum is volume-a.e. the actual coordinate derivative of the shell
  have e3 : ∫ q, (liftGen (deriv η₀) (radialProfile v R s j) q
          + liftGen (fun r => η₀ r / r) (derivProfile v R s j) q) * ψ q ∂(volume : Measure SpatialPoint)
      = ∫ q, spatialCoordDeriv (coreShell v R s) q j * ψ q ∂(volume : Measure SpatialPoint) := by
    refine integral_congr_ae ?_
    filter_upwards [spatialCoordDeriv_coreShell_ae_eq hv R s j volume_height_zero] with q hq
    rw [hq, liftD]
  -- step 4: integration by parts on the full volume (helper A)
  have e4 := coreShell_integration_by_parts hv hR s j hψ hψc
  -- step 5: back to the restricted measure and to the inner product
  have e5 : ∫ q, coreShell v R s q * spatialCoordDeriv ψ q j ∂(volume : Measure SpatialPoint)
      = ∫ q, coreShell v R s q * spatialCoordDeriv ψ q j ∂KWA3SliceMeasure.spatialMeasure :=
    integral_coreShell_mul R s _
  have e6 : (@inner ℝ _ _ (liftV₀ (coreProfileLp hv R s)) (testDerivLp hψ hψc j))
      = ∫ q, coreShell v R s q * spatialCoordDeriv ψ q j ∂KWA3SliceMeasure.spatialMeasure := by
    rw [inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [liftV₀_coreProfileLp_ae_eq hv R s, hΨ'a] with q h1 h2
    rw [h1, h2]
  rw [e1, e2, e3, e4, e5, e6]

/-! ## 3. Passage to the limit -/

/-- **The limiting derivative lift pairs to zero against every test.** -/
theorem pairing_limit {f : ℕ → ValueL2} {a : ℕ → AngularL2} {aInf : AngularL2}
    (hcore : ∀ n, CorePair (f n) (a n)) (hf : Tendsto f atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 aInf)) (s : Slot) (j : Fin 3)
    {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (@inner ℝ _ _ (liftD₀ (derivSlot s j aInf)) (testLp hψ hψc)) = 0 := by
  set Ψ := testLp hψ hψc with hΨ
  set Ψ' := testDerivLp hψ hψc j with hΨ'
  set X : ℕ → ℝ := fun n =>
    (@inner ℝ _ _ (liftGenLp deriv_η₀_measurable cVE_deriv_η₀_lt_top (dirMulLp j (valSlot s (f n)))) (Ψ)) with hXdef
  set Y : ℕ → ℝ := fun n => (@inner ℝ _ _ (liftD₀ (derivSlot s j (a n))) (Ψ)) with hYdef
  set Z : ℕ → ℝ := fun n => (@inner ℝ _ _ (liftV₀ (valSlot s (f n))) (Ψ')) with hZdef
  have hid : ∀ n, X n + Y n = - Z n := by
    intro n
    obtain ⟨w, hw, R, hR, hfw, haw⟩ := hcore n
    simp only [hXdef, hYdef, hZdef, hΨ, hΨ']
    rw [← hfw, ← haw, valSlot_valueRep]
    exact pairing_identity hw hR s j hψ hψc
  have hvs : Tendsto (fun n => valSlot s (f n)) atTop (𝓝 0) := by
    have := tendsto_valSlot s hf
    rwa [valSlot_zero] at this
  have hX : Tendsto X atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => liftGenLp deriv_η₀_measurable cVE_deriv_η₀_lt_top
        (dirMulLp j (valSlot s (f n)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 := tendsto_dirMulLp_zero j hvs
      rw [tendsto_zero_iff_norm_tendsto_zero] at h2
      simp_rw [norm_liftGenLp]
      simpa using h2.const_mul (Real.sqrt (cVE (deriv η₀)).toReal)
    have := h1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Ψ))
    simpa [hXdef, inner_zero_left] using this
  have hY : Tendsto Y atTop (𝓝 (@inner ℝ _ _ (liftD₀ (derivSlot s j aInf)) (Ψ))) :=
    (tendsto_liftDLp η₀_admissible (tendsto_derivSlot s j ha)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := Ψ))
  have hZ : Tendsto Z atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => liftV₀ (valSlot s (f n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      rw [tendsto_zero_iff_norm_tendsto_zero] at hvs
      have key : ∀ n, ‖liftV₀ (valSlot s (f n))‖ = Real.sqrt (cV η₀) * ‖valSlot s (f n)‖ := fun n => by
        rw [← Real.sqrt_sq (norm_nonneg (liftV₀ _)), norm_sq_liftV₀, Real.sqrt_mul cV_η₀_pos.le,
          Real.sqrt_sq (norm_nonneg _)]
      simp_rw [key]
      simpa using hvs.const_mul (Real.sqrt (cV η₀))
    have := h1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Ψ'))
    simpa [hZdef, inner_zero_left] using this
  have hsum : Tendsto (fun n => X n + Y n) atTop (𝓝 (0 + (@inner ℝ _ _ (liftD₀ (derivSlot s j aInf)) (Ψ)))) :=
    hX.add hY
  have hneg : Tendsto (fun n => - Z n) atTop (𝓝 (-0)) := hZ.neg
  have hfun : (fun n => X n + Y n) = fun n => - Z n := funext hid
  rw [hfun] at hsum
  have := tendsto_nhds_unique hsum hneg
  simpa using this

/-! ## 4. Separation and the derivative-slot vanishing -/

/-- **The derivative slots of the limit vanish a.e.**  This is exactly the `hderiv` obligation of the
accepted 006 reduction, now proved from `hcore`, `hf`, `ha` alone. -/
theorem derivSlot_ae_zero_of_null_limit {f : ℕ → ValueL2} {a : ℕ → AngularL2} {aInf : AngularL2}
    (hcore : ∀ n, CorePair (f n) (a n)) (hf : Tendsto f atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 aInf)) (s : Slot) (j : Fin 3) :
    ∀ᵐ u ∂σplus, aInf u (Sum.inl (s, j)) = 0 := by
  have hpair : ∀ ψ : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      ∫ q, (liftD₀ (derivSlot s j aInf) : SpatialPoint → ℝ) q * ψ q ∂KWA3SliceMeasure.spatialMeasure = 0 := by
    intro ψ hψ hψc
    have h := pairing_limit hcore hf ha s j hψ hψc
    rw [inner_eq_integral_mul] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [testLp_ae_eq hψ hψc] with q hq
    rw [hq]
  have hae : (liftD₀ (derivSlot s j aInf) : SpatialPoint → ℝ) =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 :=
    ae_eq_zero_of_integral_smooth_mul_eq_zero (Lp.memLp _) hpair
  have h0 : liftD₀ (derivSlot s j aInf) = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 hae
  have hn : ‖derivSlot s j aInf‖ ^ 2 = 0 := by
    have hsq := norm_sq_liftD₀ (derivSlot s j aInf)
    rw [h0, norm_zero] at hsq
    have hpos := cD_η₀_pos
    have h2 : cD η₀ * ‖derivSlot s j aInf‖ ^ 2 = 0 := by rw [← hsq]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hpos.ne'
    · exact h3
  have hz : derivSlot s j aInf = 0 := by
    have : ‖derivSlot s j aInf‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 hn
    exact norm_eq_zero.1 this
  filter_upwards [derivSlot_ae_eq s j aInf, Lp.coeFn_zero ℝ 2 σplus] with u h1 h2
  have h3 : aInf u (Sum.inl (s, j)) = (derivSlot s j aInf) u := h1.symm
  rw [h3, hz, h2]
  rfl

/-! ## 5. The capstone -/

/-- **The actual core-pair null limit.**  If `CorePair (f n) (a n)`, `f n → 0` in `ValueL2` and
`a n → aInf` in `AngularL2`, then `aInf = 0`.  Only `hcore`, `hf`, `ha` are consumed; witnesses and
sampling radii may vary with `n`. -/
theorem corePair_null_limit {f : ℕ → ValueL2} {a : ℕ → AngularL2}
    {aInf : AngularL2} (hcore : ∀ n, CorePair (f n) (a n))
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 aInf)) :
    aInf = 0 :=
  corePair_null_limit_of_derivSlots_ae_zero hcore hf ha
    (fun s j => derivSlot_ae_zero_of_null_limit hcore hf ha s j)

end KWAngularNullLimit

#print axioms KWAngularNullLimit.pairing_identity
#print axioms KWAngularNullLimit.pairing_limit
#print axioms KWAngularNullLimit.derivSlot_ae_zero_of_null_limit
#print axioms KWAngularNullLimit.corePair_null_limit
