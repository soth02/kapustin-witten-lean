import A3WeakDerivatives
import A1IntegralWeight
import A2AlignedQuadratic
import A3SmoothCoreTools

noncomputable section
namespace KWA3UnweightBounds
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA3WeakValue KWA3WeakDerivatives KWA1IntegralWeight KWA2AlignedQuadratic
open MeasureTheory Set Filter
open scoped ContDiff

theorem height_weight_smooth (nu : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : Point => weight nu (p 3)) halfSpace := by
  have hy : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : Point => p 3) halfSpace := (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn (s := halfSpace)
  have hd : ∀ p ∈ halfSpace, 1 + p 3 ≠ 0 := by
    intro p hp; have : 0 < p 3 := hp; linarith
  exact (hy.div (contDiffOn_const.add hy) hd).rpow_const_of_ne
    (p := nu) (fun p hp => ne_of_gt (div_pos hp (by change 0 < 1 + p 3; linarith [show 0 < p 3 from hp])))

/-- The ordinary aligned value is the height weight times the normalized value.
This total representative is used only on the open half-space. -/
def unweightedField (nu : ℝ) (X : EnergyCarrier nu) : Correction :=
  (fun p => weight nu (p 3) • (valueField nu X).1 p,
   fun p => weight nu (p 3) • (valueField nu X).2 p)

theorem unweighted_value (nu : ℝ) (X : EnergyCarrier nu) (p : Point) :
    correctionValue (unweightedField nu X) p =
      weight nu (p 3) • correctionValue (valueField nu X) p := rfl

theorem weight_inverse_on (nu : ℝ) (X : EnergyCarrier nu) :
    EqOn (correctionValue (weightedCorrection nu (unweightedField nu X)))
      (correctionValue (valueField nu X)) halfSpace := by
  intro p hp
  have hw : weight nu (p 3) ≠ 0 := ne_of_gt
    (Real.rpow_pos_of_pos (div_pos hp (by linarith [show 0 < p 3 from hp])) nu)
  change (weight nu (p 3))⁻¹ • (weight nu (p 3) • correctionValue (valueField nu X) p) = _
  rw [smul_smul,inv_mul_cancel₀ hw,one_smul]

theorem unweighted_value_memLp (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    MemLp (correctionValue (unweightedField nu X)) 4 halfSpaceMeasure := by
  have hm := ((height_weight_smooth nu).continuousOn.aestronglyMeasurable
    KWA3SmoothCoreTools.halfSpace_open.measurableSet).smul (valueField_memLp nu X).1
  apply (valueField_memLp nu X).of_le hm
  filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_bounds nu hnu p hp).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_bounds nu hnu p hp).2

/-- Actual unweighting of Hardy and derivative slots. The height derivative
adds the Hardy slot with a positive sign; no classical derivative is asserted. -/
def unweightJet (nu : ℝ) (J : JetL2) (p : Point) : JetValue :=
  weight nu (p 3) • jetShear (nu / (1 + p 3)) (J p)

theorem unweightJet_bound (nu : ℝ) (hnu : 0 ≤ nu) (J : JetL2)
    (p : Point) (hp : p ∈ halfSpace) :
    ‖unweightJet nu J p‖ ≤ (1 + nu) * ‖J p‖ := by
  have hy : 0 < p 3 := hp
  have ht : |nu / (1 + p 3)| ≤ nu := by
    rw [abs_of_nonneg (div_nonneg hnu (by linarith))]
    exact div_le_self hnu (by linarith)
  calc
    _ = weight nu (p 3) * ‖jetShear (nu / (1 + p 3)) (J p)‖ := by
      rw [unweightJet,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_bounds nu hnu p hp).1]
    _ ≤ ‖jetShear (nu / (1 + p 3)) (J p)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (weight_bounds nu hnu p hp).2
    _ ≤ (1 + |nu / (1 + p 3)|) * ‖J p‖ := jetShear_bound _ _
    _ ≤ (1 + nu) * ‖J p‖ := by gcongr

theorem unweightJet_memLp (nu : ℝ) (hnu : 0 ≤ nu) (J : JetL2) :
    MemLp (unweightJet nu J) 2 halfSpaceMeasure := by
  have hm : AEStronglyMeasurable (unweightJet nu J) halfSpaceMeasure := by
    have hw : AEStronglyMeasurable (fun p : Point => weight nu (p 3)) halfSpaceMeasure := (height_weight_smooth nu).continuousOn.aestronglyMeasurable
      KWA3SmoothCoreTools.halfSpace_open.measurableSet
    have ht : AEStronglyMeasurable (fun p : Point => nu / (1 + p 3)) halfSpaceMeasure :=
      ((measurable_const.div (measurable_const.add (measurable_pi_apply 3))).aestronglyMeasurable)
    exact hw.smul ((Lp.aestronglyMeasurable J).add
      (ht.smul (heightShift.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J))))
  apply ((Lp.memLp J).const_smul (1 + nu)).of_le hm
  filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
  simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1 + nu)]
    using unweightJet_bound nu hnu J p hp

def unweightedJetL2 (nu : ℝ) (hnu : 0 ≤ nu) (J : JetL2) : JetL2 :=
  (unweightJet_memLp nu hnu J).toLp (unweightJet nu J)

theorem unweightedJetL2_represents (nu : ℝ) (hnu : 0 ≤ nu) (J : JetL2) :
    (fun p => unweightedJetL2 nu hnu J p) =ᵐ[halfSpaceMeasure] unweightJet nu J :=
  (unweightJet_memLp nu hnu J).coeFn_toLp

theorem unweightedJetL2_norm (nu : ℝ) (hnu : 0 ≤ nu) (J : JetL2) :
    ‖unweightedJetL2 nu hnu J‖ ≤ (1 + nu) * ‖J‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [unweightedJetL2_represents nu hnu J,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p he hp
  rw [he]
  exact unweightJet_bound nu hnu J p hp

end KWA3UnweightBounds
