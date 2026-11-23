import CPhysH2OutputChart144
import CPhysChartIteratedLintegral114
import CPhysOriginalH2CartesianRows218
import CPhysSourceValueSmooth114
import Bg2Meas399
import CPhysSignedOutputFrameSquare225
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped ENNReal
namespace CPhysOriginalOutputIteratedNorm225

/-- Fin 3 coordinate chain rule: a slice coordinate derivative is the Frechet derivative
applied to the basis vector (the Fin 3 analogue of job399 `coordDeriv_eq_fderiv`). -/
theorem spatialCoordDeriv_eq_fderiv (f : Cartesian → ℝ) (z : Cartesian) (i : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    KWA3StaticSlices.spatialCoordDeriv f z i = fderiv ℝ f z (Pi.single i 1) := by
  unfold KWA3StaticSlices.spatialCoordDeriv
  have h1 : HasDerivAt (Function.update z i) (Pi.single i (1 : ℝ)) (z i) :=
    hasDerivAt_update z i (z i)
  have h2 : HasFDerivAt f (fderiv ℝ f z) (Function.update z i (z i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (z i) h1).deriv

/-- The exact right-hand side of HCR `original_h2_cartesian_rows`, as a function of the
derivative rows, the background rows and the source value. -/
noncomputable def rowsG (d : Fin 3 → R24) (ac ph : Fin 4 → R24) (w : R24) : R24 :=
  d 2 +
    mvReal X (d 0 + mvReal (kr (1 : Mat8) (ad (ac 1))) w) +
    mvReal Y (d 1 + mvReal (kr (1 : Mat8) (ad (ac 2))) w) +
    mvReal (kr Kmat0 (ad (ph 1)) + kr Kmat1 (ad (ph 2)) + kr Kmat2 (ad (ph 0))) w

/-- Measurable Cartesian representative of the signed unpacked original H2 output. -/
noncomputable def outRep (v : KWA3StaticSlices.SliceCorrection) (z : Cartesian) : R24 :=
  rowsG (fun axis k => fderiv ℝ (fun u => sourceValue v u k) z (Pi.single axis 1))
    (fun i k => KWEnergyStepC3H2Model315.Bg2Meas399.bgARep z i (fibre k))
    (fun i k => KWEnergyStepC3H2Model315.Bg2Meas399.bgPhiRep z i (fibre k))
    (sourceValue v z)

theorem outRep_eq (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (z : Cartesian) (hz : 0 < z 2) :
    (fun k : Fin 24 => Jsign (slot k) *
      KWA3OutputL2.unpack (KWEnergyStepC3H2Model315.H2 v z) (Jrow (slot k)) (fibre k)) =
      outRep v z := by
  have h := CPhysOriginalH2CartesianRows218.original_h2_cartesian_rows v hv z hz
  dsimp only at h
  rw [h]
  unfold outRep
  rw [KWEnergyStepC3H2Model315.Bg2Meas399.bgA_eq z hz,
    KWEnergyStepC3H2Model315.Bg2Meas399.bgPhi_eq z hz]
  have hd : (fun (axis : Fin 3) (k : Fin 24) =>
      fderiv ℝ (fun u => sourceValue v u k) z (Pi.single axis 1)) =
      fun axis k => KWA3StaticSlices.spatialCoordDeriv
        (fun u => sourceValue v u k) z axis :=
    funext fun axis => funext fun k =>
      (spatialCoordDeriv_eq_fderiv _ z axis
        ((CPhysSourceValueSmooth114.sourceValue_differentiable v hv k) z)).symm
  rw [hd]
  rfl

theorem density_eq (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (z : Cartesian) (hz : 0 < z 2) :
    square (fun k => ((outRep v z k : ℝ) : ℂ)) =
      ‖KWEnergyStepC3H2Model315.H2 v z‖ ^ 2 := by
  rw [← outRep_eq v hv z hz]
  exact CPhysSignedOutputFrameSquare225.signed_pack_square _

theorem meas_mvReal {B : Cartesian → Mat24} {f : Cartesian → R24}
    (hB : ∀ i k, Measurable fun z => B z i k) (hf : ∀ k, Measurable fun z => f z k)
    (i : Fin 24) : Measurable fun z => mvReal (B z) (f z) i := by
  unfold mvReal
  exact Finset.measurable_sum _ fun k _ => (hB i k).mul (hf k)

theorem meas_ad {f : Cartesian → R24} (hf : ∀ k, Measurable fun z => f z k) (a b : Fin 3) :
    Measurable fun z => ad (f z) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [ad] <;> first | exact measurable_const | exact (hf _).neg | exact hf _

theorem meas_kr {D : Cartesian → Mat3} (B : Mat8) (hD : ∀ a b, Measurable fun z => D z a b)
    (i k : Fin 24) : Measurable fun z => kr B (D z) i k := by
  unfold kr
  exact measurable_const.mul (hD _ _)

theorem meas_rowsG {d : Cartesian → Fin 3 → R24} {ac ph : Cartesian → Fin 4 → R24}
    {w : Cartesian → R24}
    (hd : ∀ a k, Measurable fun z => d z a k) (hac : ∀ a k, Measurable fun z => ac z a k)
    (hph : ∀ a k, Measurable fun z => ph z a k) (hw : ∀ k, Measurable fun z => w z k)
    (k : Fin 24) : Measurable fun z => rowsG (d z) (ac z) (ph z) (w z) k := by
  have hA1 : ∀ j, Measurable fun z => mvReal (kr (1 : Mat8) (ad (ac z 1))) (w z) j :=
    meas_mvReal (fun i k => meas_kr 1 (meas_ad (hac 1)) i k) hw
  have hA2 : ∀ j, Measurable fun z => mvReal (kr (1 : Mat8) (ad (ac z 2))) (w z) j :=
    meas_mvReal (fun i k => meas_kr 1 (meas_ad (hac 2)) i k) hw
  have hX : Measurable fun z => mvReal X (d z 0 + mvReal (kr (1 : Mat8) (ad (ac z 1))) (w z)) k :=
    meas_mvReal (B := fun _ => X) (fun _ _ => measurable_const)
      (fun j => (hd 0 j).add (hA1 j)) k
  have hY : Measurable fun z => mvReal Y (d z 1 + mvReal (kr (1 : Mat8) (ad (ac z 2))) (w z)) k :=
    meas_mvReal (B := fun _ => Y) (fun _ _ => measurable_const)
      (fun j => (hd 1 j).add (hA2 j)) k
  have hH : Measurable fun z => mvReal (kr Kmat0 (ad (ph z 1)) + kr Kmat1 (ad (ph z 2)) +
      kr Kmat2 (ad (ph z 0))) (w z) k :=
    meas_mvReal (fun i j => ((meas_kr Kmat0 (meas_ad (hph 1)) i j).add
      (meas_kr Kmat1 (meas_ad (hph 2)) i j)).add (meas_kr Kmat2 (meas_ad (hph 0)) i j)) hw k
  exact (((hd 2 k).add hX).add hY).add hH

theorem outRep_meas (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (k : Fin 24) : Measurable fun z => outRep v z k := by
  unfold outRep
  refine meas_rowsG (fun a j => ?_) (fun a j => ?_) (fun a j => ?_) (fun j => ?_) k
  · exact measurable_fderiv_apply_const ℝ (fun u => sourceValue v u j) _
  · exact (measurable_pi_apply (fibre j)).comp
      ((measurable_pi_apply a).comp KWEnergyStepC3H2Model315.Bg2Meas399.bgARep_measurable)
  · exact (measurable_pi_apply (fibre j)).comp
      ((measurable_pi_apply a).comp KWEnergyStepC3H2Model315.Bg2Meas399.bgPhiRep_measurable)
  · exact (CPhysSourceValueSmooth114.sourceValue_differentiable v hv j).continuous.measurable

/-- The strict physical hemisphere chart, defined on all of `Fin 3 → ℝ`. -/
noncomputable def chi (ξ : Fin 3 → ℝ) : Cartesian :=
  Real.exp (ξ 0) •
    ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2), Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]

theorem chi_measurable : Measurable chi := by
  refine Continuous.measurable (continuous_pi fun i => ?_)
  fin_cases i <;> simp [chi] <;> fun_prop

theorem chi_height (ξ : Fin 3 → ℝ) (h : 0 < ξ 1) : 0 < chi ξ 2 := by
  simp [chi]
  positivity

/-- The globally measurable chart density. -/
noncomputable def g (v : KWA3StaticSlices.SliceCorrection) (ξ : Fin 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (3 * ξ 0)) *
    ENNReal.ofReal (square (fun k => ((outRep v (chi ξ) k : ℝ) : ℂ)))

theorem g_measurable (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    Measurable (g v) := by
  have he : Measurable fun ξ : Fin 3 → ℝ => Real.exp (3 * ξ 0) :=
    Continuous.measurable (by fun_prop)
  have hs : Measurable fun ξ : Fin 3 → ℝ => square (fun k => ((outRep v (chi ξ) k : ℝ) : ℂ)) := by
    unfold square
    exact Finset.measurable_sum _ fun k _ =>
      ((Complex.measurable_ofReal.comp ((outRep_meas v hv k).comp chi_measurable)).norm).pow_const 2
  exact (ENNReal.measurable_ofReal.comp he).mul (ENNReal.measurable_ofReal.comp hs)

theorem g_eq (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (ξ : Fin 3 → ℝ) (h : 0 < ξ 1) :
    g v ξ = ENNReal.ofReal (Real.exp (3 * ξ 0)) * ENNReal.ofReal (‖KWEnergyStepC3H2Model315.H2 v
      (Real.exp (ξ 0) •
        ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
          Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1])‖ ^ 2) := by
  unfold g
  rw [density_eq v hv (chi ξ) (chi_height ξ h)]
  rfl

theorem original_output_norm_iterated
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2
      KWA3SliceMeasure.spatialMeasure) :
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
      ∫⁻ t : ℝ, ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
        ∫⁻ phi : ℝ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (Real.exp (3 * t)) *
            ENNReal.ofReal (‖KWEnergyStepC3H2Model315.H2 v
              (Real.exp t •
                (![s h * Real.cos phi, s h * Real.sin phi, h] : Cartesian))‖ ^ 2) := by
  rw [CPhysH2OutputChart144.h2_norm_sq_chart v hv hm2]
  have hbox : MeasurableSet
      {ξ : Fin 3 → ℝ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi} := by
    refine (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) measurable_const).inter
        ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
          (measurableSet_lt (measurable_pi_apply 2) measurable_const)))
  rw [lintegral_congr_ae ((ae_restrict_iff' hbox).2
    (Filter.Eventually.of_forall fun ξ hξ => (g_eq v hv ξ hξ.1).symm))]
  rw [CPhysChartIteratedLintegral114.chart_lintegral_iterated (g v) (g_measurable v hv)]
  refine lintegral_congr fun t => ?_
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
    (Filter.Eventually.of_forall fun h hh => ?_))
  refine lintegral_congr fun phi => ?_
  have hpos : 0 < (![t, h, phi] : Fin 3 → ℝ) 1 := hh.1
  rw [g_eq v hv ![t, h, phi] hpos]
  rfl

end CPhysOriginalOutputIteratedNorm225
