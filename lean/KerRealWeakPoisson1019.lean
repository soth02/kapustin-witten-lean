import KerRealWeakHorizontal1017
import KerRealVerticalPrimitive1010
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealWeakPoisson1019
noncomputable def lap908 (b : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, spatialCoordDeriv (fun q => spatialCoordDeriv b q j) z j

noncomputable def poissonRhs1908 (d : Data) (f : Field) (z : SpatialPoint) : ℝ :=
  spatialCoordDeriv (fun q => weight d q * co 3 0 f q) z 0 +
  spatialCoordDeriv (fun q => weight d q * co 3 1 f q) z 1 +
  spatialCoordDeriv (fun q => weight d q * co 3 2 f q) z 2

noncomputable def poissonRhs2908 (d : Data) (f : Field) (z : SpatialPoint) : ℝ :=
  spatialCoordDeriv (fun q => weight d q * co 3 0 f q) z 1 -
  spatialCoordDeriv (fun q => weight d q * co 3 1 f q) z 0 -
  spatialCoordDeriv (fun q => weight d q * co 3 3 f q) z 2

/-! ### Test-function calculus -/

/-- Moving along the `j`-th basis vector is updating the `j`-th coordinate. -/
lemma add_smul_single_eq_update1019 (x : SpatialPoint) (j : Fin 3) (t : ℝ) :
    x + t • (Pi.single j (1 : ℝ) : SpatialPoint) = Function.update x j (x j + t) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]

/-- A coordinate-slice derivative at `x j` is a line derivative along `Pi.single j 1`. -/
lemma hasLineDerivAt_of_update1019 {F : SpatialPoint → ℝ} {F' : ℝ} {x : SpatialPoint}
    {j : Fin 3} (h : HasDerivAt (fun s => F (Function.update x j s)) F' (x j)) :
    HasLineDerivAt ℝ F F' x (Pi.single j 1) := by
  have e : (fun t : ℝ => F (x + t • (Pi.single j (1 : ℝ) : SpatialPoint))) =
      fun t => (fun s => F (Function.update x j s)) (x j + t) := by
    funext t
    rw [add_smul_single_eq_update1019]
  unfold HasLineDerivAt
  rw [e]
  exact HasDerivAt.comp_const_add (x j) 0 (by simpa using h)

/-- The coordinate slice of a smooth test has derivative `spatialCoordDeriv`. -/
lemma test_hasDerivAt1019 {χ : SpatialPoint → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (z : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun s => χ (Function.update z j s)) (spatialCoordDeriv χ z j) (z j) := by
  have hupd : HasDerivAt (fun t : ℝ => Function.update z j t) (Pi.single j (1 : ℝ)) (z j) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hij : i = j
    · subst hij
      simpa using (hasDerivAt_id (z i))
    · have hconst : (fun t : ℝ => Function.update z j t i) = fun _ => z i := by
        ext t
        exact Function.update_of_ne hij t z
      rw [hconst, Pi.single_eq_of_ne hij]
      exact hasDerivAt_const (z j) (z i)
  have hdiff : DifferentiableAt ℝ χ (Function.update z j (z j)) :=
    (hχ.differentiable (by simp)) _
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt (z j) hupd
  exact hcomp.differentiableAt.hasDerivAt

/-- Coordinate derivatives of a smooth compact test supported in `spatialH` are again such tests. -/
lemma test_deriv1019 {χ : SpatialPoint → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχH : tsupport χ ⊆ spatialH) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv χ z j) ∧
      HasCompactSupport (fun z => spatialCoordDeriv χ z j) ∧
      tsupport (fun z => spatialCoordDeriv χ z j) ⊆ spatialH := by
  have hfun : (fun z => spatialCoordDeriv χ z j) =
      (fun z => fderiv ℝ χ z (Pi.single j 1)) := by
    ext z
    exact KerRealWeakHorizontal1017.spatialCoordDeriv_eq_fderiv1017 hχ z j
  refine ⟨?_, KerRealWeakHorizontal1017.hasCompactSupport_spatialCoordDeriv1017 hχc j,
    (KerRealWeakHorizontal1017.tsupport_spatialCoordDeriv_subset1017 χ j).trans hχH⟩
  rw [hfun]
  exact (contDiff_infty_iff_fderiv.mp hχ).2.clm_apply contDiff_const

/-- Smoothness of a coordinate derivative of a smooth function. -/
lemma coordDeriv_contDiff1019 {χ : SpatialPoint → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (j : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv χ z j) := by
  have hfun : (fun z => spatialCoordDeriv χ z j) =
      (fun z => fderiv ℝ χ z (Pi.single j 1)) := by
    ext z
    exact KerRealWeakHorizontal1017.spatialCoordDeriv_eq_fderiv1017 hχ z j
  rw [hfun]
  exact (contDiff_infty_iff_fderiv.mp hχ).2.clm_apply contDiff_const

/-- `spatialCoordDeriv` of a coordinate derivative is a second Fréchet derivative. -/
lemma second_coord_eq_fderiv1019 {χ : SpatialPoint → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (z : SpatialPoint) (a b : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv χ q b) z a =
      fderiv ℝ (fderiv ℝ χ) z (Pi.single a 1) (Pi.single b 1) := by
  rw [KerRealWeakHorizontal1017.spatialCoordDeriv_eq_fderiv1017 (coordDeriv_contDiff1019 hχ b) z a]
  have hfun : (fun q => spatialCoordDeriv χ q b) =
      (fun q => fderiv ℝ χ q (Pi.single b 1)) := by
    ext q
    exact KerRealWeakHorizontal1017.spatialCoordDeriv_eq_fderiv1017 hχ q b
  rw [hfun]
  have h2 : DifferentiableAt ℝ (fderiv ℝ χ) z :=
    ((contDiff_infty_iff_fderiv.mp hχ).2.differentiable (by simp)) z
  have h3 := h2.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) z)
  rw [h3.fderiv]
  simp

/-- Mixed coordinate derivatives of the smooth TEST commute (Schwarz on the test only). -/
lemma mixed1019 {χ : SpatialPoint → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (z : SpatialPoint) (a b : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv χ q b) z a =
      spatialCoordDeriv (fun q => spatialCoordDeriv χ q a) z b := by
  rw [second_coord_eq_fderiv1019 hχ, second_coord_eq_fderiv1019 hχ]
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact (hχ.contDiffAt.isSymmSndFDerivAt h2) _ _

/-! ### One-axis integration by parts against an interior compact test -/

lemma integral_spatialMeasure_eq_volume1019 {F : SpatialPoint → ℝ}
    (hF_off : ∀ z ∉ spatialH, F z = 0) :
    (∫ z, F z ∂spatialMeasure) = ∫ z, F z := by
  rw [spatialMeasure]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hF_off

lemma integrable_spatial1019 {G χ : SpatialPoint → ℝ} (hG : ContinuousOn G spatialH)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχH : tsupport χ ⊆ spatialH) :
    Integrable (fun z => G z * χ z) spatialMeasure := by
  rw [spatialMeasure]
  exact (KerRealWeakHorizontal1017.integrable_mul_of_tsupport_subset_spatialH1017
    hG hχ hχc hχH).integrableOn

/-- If `u` has, at every point of `spatialH`, the `j`-th coordinate-slice derivative `u'`
(no joint differentiability assumed), and `u`, `u'` are continuous on `spatialH`, then
`∫ u ∂_j g = -∫ u' g` for every smooth compact test `g` with `tsupport g ⊆ spatialH`. -/
theorem ibp_axis1019 (u u' g : SpatialPoint → ℝ) (j : Fin 3)
    (hu : ContinuousOn u spatialH) (hu' : ContinuousOn u' spatialH)
    (hud : ∀ z ∈ spatialH, HasDerivAt (fun t => u (Function.update z j t)) (u' z) (z j))
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hgc : HasCompactSupport g)
    (hgH : tsupport g ⊆ spatialH) :
    (∫ z, u z * spatialCoordDeriv g z j ∂spatialMeasure) =
      -∫ z, u' z * g z ∂spatialMeasure := by
  obtain ⟨hgj, hgjc, hgjH⟩ := test_deriv1019 hg hgc hgH j
  have i1 : Integrable (fun z => u z * spatialCoordDeriv g z j) volume :=
    KerRealWeakHorizontal1017.integrable_mul_of_tsupport_subset_spatialH1017
      hu hgj.continuous hgjc hgjH
  have i2 : Integrable (fun z => u' z * g z) volume :=
    KerRealWeakHorizontal1017.integrable_mul_of_tsupport_subset_spatialH1017
      hu' hg.continuous hgc hgH
  have i3 : Integrable (fun z => u z * g z) volume :=
    KerRealWeakHorizontal1017.integrable_mul_of_tsupport_subset_spatialH1017
      hu hg.continuous hgc hgH
  have hline : ∀ x : SpatialPoint, HasLineDerivAt ℝ (fun z => u z * g z)
      (u' x * g x + u x * spatialCoordDeriv g x j) x (Pi.single j 1) := by
    intro x
    apply hasLineDerivAt_of_update1019
    by_cases hx : x ∈ spatialH
    · have h1 := (hud x hx).mul (test_hasDerivAt1019 hg x j)
      simp only [Function.update_eq_self] at h1
      exact h1
    · have hx' : x ∉ tsupport g := fun h => hx (hgH h)
      have hgx : g x = 0 := image_eq_zero_of_nmem_tsupport hx'
      have hdx : spatialCoordDeriv g x j = 0 :=
        KerRealWeakHorizontal1017.spatialCoordDeriv_eq_zero_of_not_mem_tsupport1017 g hx' j
      rw [hgx, hdx, mul_zero, mul_zero, add_zero]
      have hopen : IsOpen (tsupport g)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport g)
      have hcont : Continuous (fun t : ℝ => Function.update x j t) :=
        continuous_const.update j continuous_id
      have hmem : x j ∈ (fun t : ℝ => Function.update x j t) ⁻¹' (tsupport g)ᶜ := by
        change Function.update x j (x j) ∈ (tsupport g)ᶜ
        rw [Function.update_eq_self]
        exact hx'
      have hev : (fun t => u (Function.update x j t) * g (Function.update x j t)) =ᶠ[nhds (x j)]
          fun _ => (0 : ℝ) := by
        filter_upwards [(hopen.preimage hcont).mem_nhds hmem] with t ht
        simp [image_eq_zero_of_nmem_tsupport ht]
      exact (hasDerivAt_const (x j) (0 : ℝ)).congr_of_eventuallyEq hev
  have hone : ∀ x : SpatialPoint, HasLineDerivAt ℝ (fun _ : SpatialPoint => (1 : ℝ)) 0 x
      (Pi.single j 1) := fun x => hasDerivAt_const _ _
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z => u z * g z) (f' := fun x => u' x * g x + u x * spatialCoordDeriv g x j)
    (g := fun _ => (1 : ℝ)) (g' := fun _ => (0 : ℝ)) (v := Pi.single j 1)
    (by simp only [ContinuousLinearMap.mul_apply', mul_one]; exact i2.add i1)
    (by simp only [ContinuousLinearMap.mul_apply', mul_zero]; exact integrable_zero _ _ _)
    (by simp only [ContinuousLinearMap.mul_apply', mul_one]; exact i3)
    hline hone
  simp only [ContinuousLinearMap.mul_apply', mul_zero, mul_one, integral_zero] at key
  rw [integral_add i2 i1] at key
  have off1 : ∀ z ∉ spatialH, u z * spatialCoordDeriv g z j = 0 := fun _ hz =>
    KerRealWeakHorizontal1017.mul_eq_zero_of_not_mem_spatialH1017 u hgjH hz
  have off2 : ∀ z ∉ spatialH, u' z * g z = 0 := fun _ hz =>
    KerRealWeakHorizontal1017.mul_eq_zero_of_not_mem_spatialH1017 u' hgH hz
  rw [integral_spatialMeasure_eq_volume1019 off1, integral_spatialMeasure_eq_volume1019 off2]
  linarith

/-! ### Coefficient and primitive derivatives on `spatialH` -/

/-- IBP for a smooth half-space coefficient `w * co 3 k f` along axis `j`. -/
theorem ibp_wco1019 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (k : ℕ) (j : Fin 3)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, weight d z * co 3 k f z * spatialCoordDeriv φ z j ∂spatialMeasure) =
      -∫ z, spatialCoordDeriv (fun q => weight d q * co 3 k f q) z j * φ z ∂spatialMeasure := by
  have hG := KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf k
  exact ibp_axis1019 (fun q => weight d q * co 3 k f q)
    (fun z => spatialCoordDeriv (fun q => weight d q * co 3 k f q) z j) φ j
    hG.continuousOn (KerRealDefectVerticalConstancy1014.scd_continuousOn1014 _ hG j)
    (fun z hz => KerRealOddFourCurrent902.coord_hasDeriv _ hG z hz j) hφ hφc hφH

/-- Vertical coordinate derivative of each primitive component, from I4. -/
theorem psi_update_hasDerivAt1019 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (k : Fin 2)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    HasDerivAt (fun t => psi d f (Function.update z 2 t) k)
      ((weight d z • pair (co 3 2 f z) (-co 3 3 f z)) k) (z 2) := by
  have h := (EuclideanSpace.proj k : PairValue →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (z 2)
    (KerRealVerticalPrimitive1010.psi_liftHeight_hasDerivAt1010 d hs f hf hE hker z hz)
  have e : (fun t => psi d f (Function.update z 2 t) k) =
      (fun t => (EuclideanSpace.proj k : PairValue →L[ℝ] ℝ) (psi d f (liftHeight z t))) := by
    funext t
    rw [KerRealVerticalPrimitive1010.update_two_eq_liftHeight1010]
    rfl
  rw [e]
  exact h

/-- Vertical IBP for the primitive component `k` against a smooth interior test. -/
theorem ibp_psi_vertical1019 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (k : Fin 2)
    (χ : SpatialPoint → ℝ) (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχH : tsupport χ ⊆ spatialH) :
    (∫ z, psi d f z k * spatialCoordDeriv χ z 2 ∂spatialMeasure) =
      -∫ z, (weight d z • pair (co 3 2 f z) (-co 3 3 f z)) k * χ z ∂spatialMeasure := by
  have hcont : ContinuousOn (fun z => (weight d z • pair (co 3 2 f z) (-co 3 3 f z)) k)
      spatialH := by
    have h2 := (KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf 2).continuousOn
    have h3 := (KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf 3).continuousOn
    fin_cases k
    · exact h2.congr (fun z _ => KerRealDefectVerticalConstancy1014.smul_pair0_1014 _ _ _)
    · exact (h3.neg).congr (fun z _ => by
        show (weight d z • pair (co 3 2 f z) (-co 3 3 f z) : PairValue) 1 = -(weight d z * co 3 3 f z)
        rw [KerRealDefectVerticalConstancy1014.smul_pair1_1014, mul_neg])
  exact ibp_axis1019 (fun z => psi d f z k) _ χ 2
    (KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker k)
    hcont (fun z hz => psi_update_hasDerivAt1019 d hs f hf hE hker k z hz) hχ hχc hχH

theorem weak_poisson908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, psi d f z 0 * lap908 φ z ∂spatialMeasure) =
      (∫ z, poissonRhs1908 d f z * φ z ∂spatialMeasure) ∧
    (∫ z, psi d f z 1 * lap908 φ z ∂spatialMeasure) =
      (∫ z, poissonRhs2908 d f z * φ z ∂spatialMeasure) := by
  obtain ⟨h0, h0c, h0H⟩ := test_deriv1019 hφ hφc hφH 0
  obtain ⟨h1, h1c, h1H⟩ := test_deriv1019 hφ hφc hφH 1
  obtain ⟨h2, h2c, h2H⟩ := test_deriv1019 hφ hφc hφH 2
  -- second-order tests
  have hT : ∀ a b : Fin 3,
      Continuous (fun z => spatialCoordDeriv (fun q => spatialCoordDeriv φ q b) z a) ∧
      HasCompactSupport (fun z => spatialCoordDeriv (fun q => spatialCoordDeriv φ q b) z a) ∧
      tsupport (fun z => spatialCoordDeriv (fun q => spatialCoordDeriv φ q b) z a) ⊆ spatialH := by
    intro a b
    obtain ⟨hb, hbc, hbH⟩ := test_deriv1019 hφ hφc hφH b
    obtain ⟨hab, habc, habH⟩ := test_deriv1019 hb hbc hbH a
    exact ⟨hab.continuous, habc, habH⟩
  have hp0 := KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker 0
  have hp1 := KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker 1
  have iP : ∀ (k : Fin 2) (a b : Fin 3), Integrable
      (fun z => psi d f z k * spatialCoordDeriv (fun q => spatialCoordDeriv φ q b) z a)
      spatialMeasure := by
    intro k a b
    exact integrable_spatial1019
      (KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker k)
      (hT a b).1 (hT a b).2.1 (hT a b).2.2
  have iR : ∀ (k : ℕ) (j : Fin 3), Integrable
      (fun z => spatialCoordDeriv (fun q => weight d q * co 3 k f q) z j * φ z) spatialMeasure := by
    intro k j
    have hG := KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf k
    exact integrable_spatial1019 (KerRealDefectVerticalConstancy1014.scd_continuousOn1014 _ hG j)
      hφ.continuous hφc hφH
  -- D3 applied to the differentiated tests ∂₀φ and ∂₁φ
  have W0 := KerRealWeakHorizontal1017.weak_horizontal908 d hs f hf hE hker _ h0 h0c h0H
  have W1 := KerRealWeakHorizontal1017.weak_horizontal908 d hs f hf hE hker _ h1 h1c h1H
  -- I4-derived vertical IBP against ∂₂φ
  have V0 := ibp_psi_vertical1019 d hs f hf hE hker 0 _ h2 h2c h2H
  have V1 := ibp_psi_vertical1019 d hs f hf hE hker 1 _ h2 h2c h2H
  -- coefficient IBP against φ
  have C00 := ibp_wco1019 d hs f hf 0 0 φ hφ hφc hφH
  have C11 := ibp_wco1019 d hs f hf 1 1 φ hφ hφc hφH
  have C22 := ibp_wco1019 d hs f hf 2 2 φ hφ hφc hφH
  have C01 := ibp_wco1019 d hs f hf 0 1 φ hφ hφc hφH
  have C10 := ibp_wco1019 d hs f hf 1 0 φ hφ hφc hφH
  have C32 := ibp_wco1019 d hs f hf 3 2 φ hφ hφc hφH
  have hsym : ∀ z, spatialCoordDeriv (fun q => spatialCoordDeriv φ q 0) z 1 =
      spatialCoordDeriv (fun q => spatialCoordDeriv φ q 1) z 0 := fun z => mixed1019 hφ z 1 0
  have e20 : (fun z => (weight d z • pair (co 3 2 f z) (-co 3 3 f z) : PairValue) 0 *
      spatialCoordDeriv φ z 2) = fun z => weight d z * co 3 2 f z * spatialCoordDeriv φ z 2 := by
    funext z
    rw [KerRealDefectVerticalConstancy1014.smul_pair0_1014]
  have e21 : (fun z => (weight d z • pair (co 3 2 f z) (-co 3 3 f z) : PairValue) 1 *
      spatialCoordDeriv φ z 2) = fun z => -(weight d z * co 3 3 f z * spatialCoordDeriv φ z 2) := by
    funext z
    rw [KerRealDefectVerticalConstancy1014.smul_pair1_1014]
    ring
  rw [e20] at V0
  rw [e21, integral_neg] at V1
  constructor
  · have hL : (fun z => psi d f z 0 * lap908 φ z) = fun z =>
        ((psi d f z 0 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 0) z 0 +
          psi d f z 1 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 0) z 1) +
        (psi d f z 0 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 1) z 1 -
          psi d f z 1 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 1) z 0)) +
        psi d f z 0 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 2) z 2 := by
      funext z
      simp only [lap908, Fin.sum_univ_three]
      rw [hsym z]
      ring
    have hR : (fun z => poissonRhs1908 d f z * φ z) = fun z =>
        (spatialCoordDeriv (fun q => weight d q * co 3 0 f q) z 0 * φ z +
          spatialCoordDeriv (fun q => weight d q * co 3 1 f q) z 1 * φ z) +
        spatialCoordDeriv (fun q => weight d q * co 3 2 f q) z 2 * φ z := by
      funext z
      simp only [poissonRhs1908]
      ring
    have s1 := integral_add (((iP 0 0 0).add (iP 1 1 0)).add ((iP 0 1 1).sub (iP 1 0 1)))
      (iP 0 2 2)
    have s2 := integral_add ((iP 0 0 0).add (iP 1 1 0)) ((iP 0 1 1).sub (iP 1 0 1))
    have s3 := integral_add ((iR 0 0).add (iR 1 1)) (iR 2 2)
    have s4 := integral_add (iR 0 0) (iR 1 1)
    simp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3 s4
    rw [hL, hR, s1, s2, s3, s4, W0.1, W1.2, V0]
    linarith
  · have hL : (fun z => psi d f z 1 * lap908 φ z) = fun z =>
        ((psi d f z 0 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 1) z 0 +
          psi d f z 1 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 1) z 1) -
        (psi d f z 0 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 0) z 1 -
          psi d f z 1 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 0) z 0)) +
        psi d f z 1 * spatialCoordDeriv (fun q => spatialCoordDeriv φ q 2) z 2 := by
      funext z
      simp only [lap908, Fin.sum_univ_three]
      rw [hsym z]
      ring
    have hR : (fun z => poissonRhs2908 d f z * φ z) = fun z =>
        (spatialCoordDeriv (fun q => weight d q * co 3 0 f q) z 1 * φ z -
          spatialCoordDeriv (fun q => weight d q * co 3 1 f q) z 0 * φ z) -
        spatialCoordDeriv (fun q => weight d q * co 3 3 f q) z 2 * φ z := by
      funext z
      simp only [poissonRhs2908]
      ring
    have s1 := integral_add (((iP 0 0 1).add (iP 1 1 1)).sub ((iP 0 1 0).sub (iP 1 0 0)))
      (iP 1 2 2)
    have s2 := integral_sub ((iP 0 0 1).add (iP 1 1 1)) ((iP 0 1 0).sub (iP 1 0 0))
    have s3 := integral_sub ((iR 0 1).sub (iR 1 0)) (iR 3 2)
    have s4 := integral_sub (iR 0 1) (iR 1 0)
    simp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3 s4
    rw [hL, hR, s1, s2, s3, s4, W1.1, W0.2, V1]
    linarith

end KerRealWeakPoisson1019
