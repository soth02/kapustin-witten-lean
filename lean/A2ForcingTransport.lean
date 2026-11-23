import A2ForcingRegularity
import A3OutputL2
import A1GeometryInverse
import WeightedAugmentedSource
import FermiVolumeChange

noncomputable section
namespace KWA2ForcingTransport
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetEnergy
open KWAlignedAugmentedSource KWWeightedAugmentedSource
open MeasureTheory Set Filter
open scoped ENNReal Topology
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

/-- Exact inverse change of variables for the actual height-preserving alignment. -/
theorem alignment_integral (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (g : Point → ℝ≥0∞) :
    (∫⁻p, g (alignment d s p) ∂halfSpaceMeasure) =
      ∫⁻q, ENNReal.ofReal |(fderiv ℝ (Function.invFun (alignment d s)) q).det| * g q
        ∂halfSpaceMeasure := by
  let H := Function.invFun (alignment d s)
  have hright := Function.rightInverse_invFun hg.2.1.surjective
  have hleft := Function.leftInverse_invFun hg.2.1.injective
  have him : H '' halfSpace = halfSpace := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      change 0 < H p 3
      simpa only [H,inverse_alignment_height d s hg.2.1.surjective] using hp
    · intro hq
      refine ⟨alignment d s q, ?_, hleft q⟩
      simpa only [halfSpace,Set.mem_setOf_eq,alignment_height] using hq
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (show MeasurableSet halfSpace from isOpen_lt continuous_const (continuous_apply 3) |>.measurableSet)
    (fun p (_ : p∈halfSpace) =>
      (hg.2.2.2.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt.hasFDerivWithinAt)
    hright.injective.injOn (fun p => g (alignment d s p))
  rw [him] at hh
  have hr : ∀q, alignment d s (Function.invFun (alignment d s) q)=q := hright
  simpa only [halfSpaceMeasure,hr] using hh

private theorem linear_norm_bound (L : Point →L[ℝ] Point) (M : ℝ) (hM : 0≤M)
    (hb : ∀i j, |L (coordinateVector j) i|≤M) : ‖L‖≤4*M := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have he : x=∑j:Fin 4, x j • coordinateVector j := by
    ext i
    simp [coordinateVector,Finset.sum_apply,Pi.single_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤4*M*‖x‖)).mpr
  intro i
  calc
    ‖L x i‖ = |∑j:Fin 4,x j*L (coordinateVector j) i| := by
      conv_lhs => rw [he]
      simp [map_sum,map_smul,Finset.sum_apply]
    _ ≤ ∑j:Fin 4,|x j*L (coordinateVector j) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_j:Fin 4,‖x‖*M := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x j) (hb i j) (abs_nonneg _) (norm_nonneg _))
    _ = 4*M*‖x‖ := by simp; ring

private theorem det_bound (M : ℝ) (_hM : 0≤M) :
    ∃D:ℝ, 0≤D ∧ ∀L:Point→L[ℝ]Point, ‖L‖≤4*M → |L.det|≤D := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Point→L[ℝ]Point) (4*M)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  exact ⟨max D 0,le_max_right _ _,fun L hL =>
    (hD L (by simpa only [Metric.mem_closedBall,dist_zero_right] using hL)).trans (le_max_left _ _)⟩


private theorem geometry_bounds (d : Data) (hd : ValidData d) :
    ∃M D:ℝ, 0≤M ∧ 0≤D ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude,
      amplitudeSize s<rho → ValidGeometry d s ∧
      (∀p:Point, p∈halfSpace → ∀a i, |jacobian (alignment d s) p a i|≤M) ∧
      (∀q:Point, q∈halfSpace → |(fderiv ℝ (Function.invFun (alignment d s)) q).det|≤D) := by
  obtain ⟨C,hC,r,hr,hb⟩ := KWA1GeometryInverse.uniform_matrix_bounds d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨D,hD,hdet⟩ := det_bound (C+1) (by positivity)
  refine ⟨C+1,D,by positivity,hD,min r (min rg 1),lt_min hr (lt_min hrg zero_lt_one),?_⟩
  intro s hs
  have hsr := hs.trans_le (min_le_left _ _)
  have hsg := (hs.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hs1 := (hs.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hgeo := (hg s hsg).1
  have hn (J:Matrix (Fin 4) (Fin 4) ℝ) (hJ:‖J-1‖≤C*amplitudeSize s) : ‖J‖≤C+1 := by
    calc
      ‖J‖≤‖J-1‖+‖(1:Matrix (Fin 4) (Fin 4) ℝ)‖ := by
        have he:J=(J-1)+1:=by abel
        conv_lhs => rw [he]
        exact norm_add_le _ _
      _≤C*amplitudeSize s+1 := add_le_add hJ (by simp)
      _≤C+1 := by nlinarith
  refine ⟨hgeo,?_,?_⟩
  · intro p hp a i
    exact ((norm_le_pi_norm (jacobian (alignment d s) p a) i).trans
      (norm_le_pi_norm (jacobian (alignment d s) p) a)).trans (hn _ (hb s hsr p hp).1)
  · intro q hq
    let p := Function.invFun (alignment d s) q
    have he : alignment d s p=q := Function.rightInverse_invFun hgeo.2.1.surjective q
    have hp : p∈halfSpace := by
      change 0<p 3
      simpa only [p,inverse_alignment_height d s hgeo.2.1.surjective] using hq
    apply hdet
    apply linear_norm_bound _ _ (by positivity)
    intro a i
    have hk := hn _ (hb s hsr p hp).2.1
    rw [he] at hk
    exact ((norm_le_pi_norm (jacobian (Function.invFun (alignment d s)) q a) i).trans
      (norm_le_pi_norm (jacobian (Function.invFun (alignment d s)) q) a)).trans hk

/-- Bounded transport of the actual eight-row weighted density. All geometry
constants precede the amplitude and the output. No measurability or finite
integral is assumed for this extended-integral inequality. -/
theorem weighted_transport_bound (d : Data) (hd : ValidData d) :
    ∃C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      ∀nu:ℝ, ∀E:Output,
      (∫⁻p, ENNReal.ofReal (density (weightedOutput nu (coordinatePullback (alignment d s) E) p))
        ∂halfSpaceMeasure) ≤ ENNReal.ofReal C *
      (∫⁻q, ENNReal.ofReal (density (weightedOutput nu E q)) ∂halfSpaceMeasure) := by
  obtain ⟨M,D,hM,hD,r,hr,hb⟩ := geometry_bounds d hd
  let B : ℝ := 24*(max (12*M^2) 1)^2
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B*D,mul_nonneg hB hD,r,hr,?_⟩
  intro s hs nu E
  obtain ⟨hg,hJ,hdet⟩ := hb s hs
  let g : Point→ℝ≥0∞ := fun q=> ENNReal.ofReal (density (weightedOutput nu E q))
  have hpoint : ∀ᵐp ∂halfSpaceMeasure,
      ENNReal.ofReal (density (weightedOutput nu (coordinatePullback (alignment d s) E) p))
      ≤ ENNReal.ofReal B*g (alignment d s p) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet halfSpace from
      (isOpen_lt continuous_const (continuous_apply 3)).measurableSet)] with p hp
    rw [←alignment_weight_commutes]
    have he := coordinate_density_bound (alignment d s) (weightedOutput nu E) p M hM (hJ p hp)
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (ENNReal.ofReal_mul hB)
  have hcompose : (∫⁻p,g (alignment d s p) ∂halfSpaceMeasure) ≤
      ENNReal.ofReal D*(∫⁻q,g q ∂halfSpaceMeasure) := by
    rw [alignment_integral d s hg]
    calc
      _≤∫⁻q,ENNReal.ofReal D*g q ∂halfSpaceMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet halfSpace from
          (isOpen_lt continuous_const (continuous_apply 3)).measurableSet)] with q hq
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hdet q hq)) _
      _= _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc
    _≤∫⁻p,ENNReal.ofReal B*g (alignment d s p) ∂halfSpaceMeasure := lintegral_mono_ae hpoint
    _=ENNReal.ofReal B*(∫⁻p,g (alignment d s p) ∂halfSpaceMeasure) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal B*(ENNReal.ofReal D*(∫⁻q,g q ∂halfSpaceMeasure)) := mul_le_mul_left' hcompose _
    _=ENNReal.ofReal (B*D)*(∫⁻q,g q ∂halfSpaceMeasure) := by rw [ENNReal.ofReal_mul hB,mul_assoc]


/-- The actual aligned zero-correction residual inherits041's quadratic
integral bound, with exactly the original scalar and exponent premises. -/
theorem forcing_integral_bound (d:Data) (hd:ValidData d) (hI0:KWTargetScalarImport.I0 d)
    (nu beta:ℝ) (hnu:0≤nu) (hb1:1<beta) (hb2:beta<2)
    (hgap:3/2+nu<beta) (hThin:KWTargetScalarResidualInput.ThinScalarJets d beta) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      (∫⁻p,ENNReal.ofReal (density (KWRegularityImports.residual d nu s 0 p))
        ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) := by
  obtain ⟨C,hC,r,hr,htransport⟩ := weighted_transport_bound d hd
  obtain ⟨K,hK,rr,hrr,hphysical⟩ := physical_augmented_global_bound d hd hI0
    nu beta hnu hb1 hb2 hgap hThin
  refine ⟨C*K,mul_nonneg hC hK,min r rr,lt_min hr hrr,?_⟩
  intro s hs
  have hz : correctionPullback (Function.invFun (alignment d s)) (0:Correction)=0 := by
    apply Prod.ext <;> ext q i k <;> simp [correctionPullback,oneFormPullback]
  simp only [KWRegularityImports.residual,hz]
  calc
    _≤ENNReal.ofReal C*(∫⁻p,ENNReal.ofReal
      (density (weightedOutput nu (augmentedSource (approximation d s) 0) p)) ∂halfSpaceMeasure) :=
      htransport s (hs.trans_le (min_le_left _ _)) nu _
    _≤ENNReal.ofReal C*ENNReal.ofReal (K*(amplitudeSize s)^2) :=
      mul_le_mul_left' (hphysical s (hs.trans_le (min_le_right _ _))).1 _
    _=ENNReal.ofReal (C*K*(amplitudeSize s)^2) := by rw [←ENNReal.ofReal_mul hC]; congr 1; ring

/-- A genuineOutputL2 forcing: actual measurability and finite integral are
both derived. The norm is the Euclidean24-component source norm. -/
theorem forcing_memLp_bound (d:Data) (hd:ValidData d) (hI0:KWTargetScalarImport.I0 d)
    (nu beta:ℝ) (hnu:0≤nu) (hb1:1<beta) (hb2:beta<2)
    (hgap:3/2+nu<beta) (hThin:KWTargetScalarResidualInput.ThinScalarJets d beta) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      MemLp (fun p=>KWA3OutputL2.pack (KWRegularityImports.residual d nu s 0 p)) 2 halfSpaceMeasure ∧
      KWQuadraticEnergy.sourceNorm (KWRegularityImports.residual d nu s 0)
        ≤ENNReal.ofReal (C*amplitudeSize s) := by
  obtain ⟨K,hK,r,hr,hbound⟩ := forcing_integral_bound d hd hI0 nu beta hnu hb1 hb2 hgap hThin
  obtain ⟨rr,hrr,hreg⟩ := KWA2ForcingRegularity.small_forcing_regular d hd hI0.smooth
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,min r rr,lt_min hr hrr,?_⟩
  intro s hs
  have ha:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have hn : KWQuadraticEnergy.sourceNorm (KWRegularityImports.residual d nu s 0)
      ≤ENNReal.ofReal (Real.sqrt K*amplitudeSize s) := by
    have ht := ENNReal.rpow_le_rpow (hbound s (hs.trans_le (min_le_left _ _))) (by norm_num : (0:ℝ)≤1/2)
    change KWQuadraticEnergy.sourceNorm (KWRegularityImports.residual d nu s 0)≤_ at ht
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (sq_nonneg _)) (by norm_num),
      ←Real.sqrt_eq_rpow,Real.sqrt_mul hK,Real.sqrt_sq_eq_abs,abs_of_nonneg ha] at ht
    exact ht
  refine ⟨⟨?_,?_⟩,hn⟩
  · exact KWA3OutputL2.packMap.continuous.comp_aestronglyMeasurable
      (hreg s (hs.trans_le (min_le_right _ _)) nu).2
  · rw [KWA3OutputL2.packed_eLpNorm]
    exact hn.trans_lt ENNReal.ofReal_lt_top

end KWA2ForcingTransport
