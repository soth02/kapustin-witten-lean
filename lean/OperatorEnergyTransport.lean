import AngularL2Lift

/-! # Packet 015: transport of the actual operator-output energy (consumer A)

For every actual `hv : SliceCore v`, on the **same accepted `jointCurve hv`**,

    ConeEnergy Gamma J B (jointCurve hv) = ∫ z, ‖physOperator v z‖ ^ 2 ∂spatialMeasure

with `ConeEnergy Γ J B w = ∫ r in Ioi 0, r ^ 2 * ‖Hcone Γ J B w r‖ ^ 2` (`work/opus-lean-007/src/CConeEnergy.lean`),
`Hcone Γ J B w r = Γ (J (deriv w r) + r⁻¹ • (J (w r) + B (w r)))` (the `J(w)/r` term kept), `spatialMeasure =
volume.restrict spatialH` on `SpatialPoint = Fin 3 → ℝ`, `σplus = toSphere.restrict Splus`, and the `r ^ 2` polar
Jacobian of the accepted `lintegral_spatialMeasure_polar` (`work/opus-lean-008/src/CPhysPolar.lean`).

Route.  (1) `physOperator v` is measurable on the carrier for `SliceCore v` (smooth compactly supported coefficients,
continuous coordinate derivatives `coordDeriv_continuous`, measurable background coefficients).  (2) The weighted
density `r ↦ r ^ 2 * ‖Hcone … r‖ ^ 2` is integrable on `(0,∞)`: continuous on a compact interval `[c,d] ⊆ (0,∞)`
containing the support of the core curve and zero outside it (`integrableOn_Ioi`).  (3) At each `r > 0` the accepted
one-radius identity `norm_Hcone_jointCurve_sq` is upgraded to an extended-integral identity through the actual
integrability of `‖Hcone … r‖ ^ 2` (`memLp_two_iff_integrable_sq_norm`), a fixed-radius null set only.  (4) The
extended polar formula transports the extended integral; finiteness of the half-line side then yields the real
integrability of `‖physOperator v z‖ ^ 2` on the carrier and the real-integral identity.  Extended-integral and
real-integral steps are kept distinct: no equality is obtained by totalization.

Not here: symmetry, form nonnegativity, the reverse graph bound, an inverse, or the original output normalization
(consumer B, `OutputNormalization.lean` / `OperatorEnergyOriginal.lean`). -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWValueSmooth KWAngularSmooth
open KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports KWCConeTransport KWCConeEnergy
open KWCCoreSupport KWConeFubini
open scoped ENNReal

variable {v : SliceCorrection}

/-! ## 1. Measurability of the actual physical operator on the carrier -/

theorem measurable_slot_sp {F : SpatialPoint → ValueVec} (hF : Measurable F) (s : Slot) :
    Measurable (fun z => F z s) :=
  (measurable_pi_apply s).comp ((EuclideanSpace.measurableEquiv Slot).measurable.comp hF)

theorem measurable_of_slots_sp {F : SpatialPoint → ValueVec} (h : ∀ s, Measurable (fun z => F z s)) :
    Measurable F :=
  (EuclideanSpace.measurableEquiv Slot).symm.measurable.comp (measurable_pi_lambda _ h)

theorem measurable_formAct_sp (M : Fin 8 → Fin 8 → ℝ) {F : SpatialPoint → ValueVec} (hF : Measurable F) :
    Measurable (fun z => formAct M (F z)) :=
  measurable_of_slots_sp (fun s => by
    simp only [formAct_apply]
    exact Finset.measurable_sum _ (fun f _ => measurable_const.mul (measurable_slot_sp hF _)))

theorem measurable_lieAct_sp {φ : SpatialPoint → Fin 3 → ℝ} (hφ : ∀ k, Measurable (fun z => φ z k))
    {F : SpatialPoint → ValueVec} (hF : Measurable F) :
    Measurable (fun z => lieAct (φ z) (F z)) :=
  measurable_of_slots_sp (fun s => by
    simp only [lieAct_apply, bracket_eq_cyclic]
    exact ((hφ _).mul (measurable_slot_sp hF _)).sub ((hφ _).mul (measurable_slot_sp hF _)))

theorem measurable_vsum_sp {ι : Type*} (t : Finset ι) {V : ι → SpatialPoint → ValueVec}
    (h : ∀ i, Measurable (V i)) : Measurable (fun z => ∑ i ∈ t, V i z) :=
  measurable_of_slots_sp (fun s => by
    simp only [PiLp_sum_apply]
    exact Finset.measurable_sum _ (fun i _ => measurable_slot_sp (h i) s))

theorem measurable_vadd_sp {F G : SpatialPoint → ValueVec} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun z => F z + G z) :=
  measurable_of_slots_sp (fun s => by
    simp only [PiLp.add_apply]
    exact (measurable_slot_sp hF s).add (measurable_slot_sp hG s))

theorem continuous_spatialR : Continuous spatialR := by
  unfold spatialR
  exact Real.continuous_sqrt.comp (by fun_prop)

theorem measurable_spatialA (i : Fin 4) (k : Fin 3) : Measurable (fun z : SpatialPoint => spatialA z i k) := by
  have hR : Measurable spatialR := continuous_spatialR.measurable
  fin_cases i <;> fin_cases k <;> simp [spatialA] <;> fun_prop

theorem measurable_spatialPhi (i : Fin 4) (k : Fin 3) : Measurable (fun z : SpatialPoint => spatialPhi z i k) := by
  have hR : Measurable spatialR := continuous_spatialR.measurable
  fin_cases i <;> fin_cases k <;> simp [spatialPhi] <;> fun_prop

theorem measurable_valueAt (hv : SliceCore v) : Measurable (fun z => valueAt v z) :=
  measurable_of_slots_sp (fun s => by
    simp only [valueAt_apply]
    exact (sliceCoefficient_core v hv s).1.continuous.measurable)

theorem measurable_derivAt (hv : SliceCore v) (j : Fin 3) : Measurable (fun z => derivAt v z j) :=
  measurable_of_slots_sp (fun s => by
    simp only [derivAt_apply]
    exact (coordDeriv_continuous (sliceCoefficient_core v hv s).1 j).measurable)

/-- **The actual physical operator is measurable on the carrier** for every core. -/
theorem measurable_physOperator (hv : SliceCore v) : Measurable (physOperator v) := by
  unfold physOperator
  refine measurable_vadd_sp (measurable_vadd_sp ?_ ?_) ?_
  · exact measurable_vsum_sp _ (fun j => measurable_formAct_sp _ (measurable_derivAt hv j))
  · exact measurable_vsum_sp _ (fun j => measurable_formAct_sp _
      (measurable_lieAct_sp (fun k => measurable_spatialA _ k) (measurable_valueAt hv)))
  · exact measurable_vsum_sp _ (fun i => measurable_formAct_sp _
      (measurable_lieAct_sp (fun k => measurable_spatialPhi i k) (measurable_valueAt hv)))

theorem norm_sq_eq_sum_sq (x : ValueVec) : ‖x‖ ^ 2 = ∑ s, x s ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun s _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs]

theorem measurable_physOperator_sq (hv : SliceCore v) : Measurable (fun z => ‖physOperator v z‖ ^ 2) := by
  simp only [norm_sq_eq_sum_sq]
  exact Finset.measurable_sum _ (fun s _ => (measurable_slot_sp (measurable_physOperator hv) s).pow_const 2)

/-! ## 2. Integrability of the weighted cone density on the half line -/

theorem hcone_zero_outside (hv : SliceCore v) {c d x : ℝ} (hsub : tsupport (jointCurve hv) ⊆ Ioo c d)
    (hx : x ∉ Icc c d) : Hcone Gamma J B (jointCurve hv) x = 0 := by
  show Gamma (J (deriv (jointCurve hv) x) + x⁻¹ • (J (jointCurve hv x) + B (jointCurve hv x))) = 0
  rw [deriv_zero_outside hsub hx, field_zero_outside hsub hx]
  simp

theorem hcone_continuousOn (hv : SliceCore v) {c d : ℝ} (hc : 0 < c) :
    ContinuousOn (fun r => r ^ 2 * ‖Hcone Gamma J B (jointCurve hv) r‖ ^ 2) (Icc c d) := by
  have hw := jointCurve_coreField hv
  have hd : Continuous (deriv (jointCurve hv)) := hw.contDiff.continuous_deriv (by simp)
  have hcont : ContinuousOn (fun r => Hcone Gamma J B (jointCurve hv) r) (Icc c d) := by
    show ContinuousOn (fun r => Gamma (J (deriv (jointCurve hv) r)
      + r⁻¹ • (J (jointCurve hv r) + B (jointCurve hv r)))) (Icc c d)
    refine Gamma.continuous.comp_continuousOn ?_
    refine ((J.continuous.comp hd).continuousOn).add ?_
    refine ContinuousOn.smul ?_ ((J.continuous.comp hw.contDiff.continuous).add
      (B.continuous.comp hw.contDiff.continuous)).continuousOn
    exact continuousOn_inv₀.mono (fun x hx => Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le hc hx.1).ne')
  exact ((continuous_id.pow 2).continuousOn).mul (hcont.norm.pow 2)

/-- **Integrability of the weighted cone density** `r ↦ r ^ 2 * ‖Hcone … r‖ ^ 2` on `(0,∞)`. -/
theorem hcone_sq_integrableOn (hv : SliceCore v) :
    IntegrableOn (fun r => r ^ 2 * ‖Hcone Gamma J B (jointCurve hv) r‖ ^ 2) (Ioi (0:ℝ)) := by
  obtain ⟨c, d, hc, _, hsub⟩ := (jointCurve_coreField hv).exists_interval
  refine integrableOn_Ioi (d := d) hc (hcone_continuousOn hv (d := d) hc) (fun x hx => ?_)
  rw [hcone_zero_outside hv hsub hx]
  simp

/-! ## 3. The fixed-radius identity as an extended integral -/

/-- At `r > 0`, the one-radius `L²` identity holds for the extended integral, through the actual integrability of
`‖Hcone … r‖ ^ 2` on `σplus` (fixed-radius null set only). -/
theorem lintegral_physOperator_polar (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ∫⁻ u, ENNReal.ofReal (‖physOperator v (polarR r u)‖ ^ 2) ∂σplus
      = ENNReal.ofReal (‖Hcone Gamma J B (jointCurve hv) r‖ ^ 2) := by
  have hL : Integrable (fun u => ‖Hcone Gamma J B (jointCurve hv) r u‖ ^ 2) σplus :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hint : Integrable (fun u => ‖physOperator v (polarR r u)‖ ^ 2) σplus :=
    hL.congr ((Hcone_jointCurve_ae hv hr).mono (fun u hu => by simp only [hu]))
  rw [norm_Hcone_jointCurve_sq hv hr]
  exact (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (fun u => sq_nonneg _))).symm

/-! ## 4. Transport over all radii -/

/-- **Extended-integral transport**: the carrier integral of `‖physOperator‖ ^ 2` is the half-line integral of the
`r ^ 2`-weighted cone density, with the actual measures. -/
theorem lintegral_physOperator_sq_eq (hv : SliceCore v) :
    ∫⁻ z, ENNReal.ofReal (‖physOperator v z‖ ^ 2) ∂spatialMeasure
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2 * ‖Hcone Gamma J B (jointCurve hv) r‖ ^ 2) := by
  rw [lintegral_spatialMeasure_polar _ ((measurable_physOperator_sq hv).ennreal_ofReal)]
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall (fun r hr => ?_)))
  have hr : (0:ℝ) < r := hr
  beta_reduce
  rw [ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  exact lintegral_physOperator_polar hv hr

/-- **Real integrability of the operator-output density on the carrier.** -/
theorem physOperator_sq_integrable (hv : SliceCore v) :
    Integrable (fun z => ‖physOperator v z‖ ^ 2) spatialMeasure := by
  refine ⟨(measurable_physOperator_sq hv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => sq_nonneg _)),
    lintegral_physOperator_sq_eq hv]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun r => by positivity))).mp
    (hcone_sq_integrableOn hv).hasFiniteIntegral

/-- **Consumer A: the normalized operator-output energy.**  On the same accepted joint curve,
`ConeEnergy Gamma J B (jointCurve hv) = ∫ z, ‖physOperator v z‖ ^ 2 ∂spatialMeasure`, with both sides real
integrals of integrable functions (`hcone_sq_integrableOn`, `physOperator_sq_integrable`). -/
theorem coneEnergy_eq_physical_energy (hv : SliceCore v) :
    ConeEnergy Gamma J B (jointCurve hv) = ∫ z, ‖physOperator v z‖ ^ 2 ∂spatialMeasure := by
  unfold ConeEnergy
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun r => by positivity))
      (hcone_sq_integrableOn hv).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun z => sq_nonneg _))
      (measurable_physOperator_sq hv).aestronglyMeasurable,
    lintegral_physOperator_sq_eq hv]

end KWAngularOperator

#print axioms KWAngularOperator.measurable_physOperator
#print axioms KWAngularOperator.hcone_sq_integrableOn
#print axioms KWAngularOperator.lintegral_physOperator_polar
#print axioms KWAngularOperator.physOperator_sq_integrable
#print axioms KWAngularOperator.coneEnergy_eq_physical_energy
