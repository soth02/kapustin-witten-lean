import KerRealOriginalCylinderExecution1161
import KerRealRestrictedPolar1163
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KerRealCylinderPolarMass1163
open KWCylinderObjects796 KWE3JetCarrier121 KWCSliceJets
open KWKerRealSourceBindCore717 KWA3SliceMeasure

/-- Nonnegative exponential substitution, without any integrability premise. -/
theorem lintegral_exp_substitution (z0 : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (Real.exp z0), g r) =
      ∫⁻ z in Ioi z0, ENNReal.ofReal (Real.exp z) * g (Real.exp z) := by
  have himg : Real.exp '' Ioi z0 = Ioi (Real.exp z0) := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Real.exp_lt_exp.mpr hz
    · intro hr
      have hr0 : 0 < r := (Real.exp_pos z0).trans hr
      refine ⟨Real.log r, ?_, Real.exp_log hr0⟩
      apply Real.exp_lt_exp.mp
      rwa [Real.exp_log hr0]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    measurableSet_Ioi
    (fun z (_ : z ∈ Ioi z0) => (Real.hasDerivAt_exp z).hasDerivWithinAt.hasFDerivWithinAt)
    Real.exp_injective.injOn g
  simpa only [himg, ContinuousLinearMap.det_one_smulRight,
    abs_of_pos (Real.exp_pos _)] using h

/-- The actual selected representative has the Hardy pointwise upper bound.
The origin is covered using ENNReal's total division. -/
theorem hardy_pointwise (X : E3) (x : Space) :
    ‖realize X ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ₑ ^ 2 /
      ENNReal.ofReal (‖x‖ ^ 2) ≤
    ‖hardyPart (X : SliceJetL2) ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ₑ ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp [realize]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcoord : |x 2| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    have hreal :
        ‖realize X ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ ^ 2 ≤
        ‖x‖ ^ 2 *
          ‖hardyPart (X : SliceJetL2) ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ ^ 2 := by
      simp only [realize, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hcoord 2) (sq_nonneg _)
    apply (ENNReal.div_le_iff (by simpa using (sq_pos_of_pos hn).ne')
      ENNReal.ofReal_ne_top).2
    rw [mul_comm]
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm] using ENNReal.ofReal_le_ofReal hreal

/-- Nonnegative version of the accepted normalization, retaining the same field. -/
theorem cylinder_enorm_sq (X : E3) (z : ℝ) (p : Sphere) :
    ‖cylinder X z p‖ₑ ^ 2 =
      (1 / 4 : ℝ≥0∞) * ENNReal.ofReal (Real.exp z) *
        ‖realize X (fun i => Real.exp z * p.val i)‖ₑ ^ 2 := by
  have h := congrArg ENNReal.ofReal
    (KerRealOriginalCylinderExecution1161.cylinder_norm_sq X z p)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp z / 4),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  norm_num only [ENNReal.ofReal_ofNat] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using h

/-- The spatial weighted mass is controlled for every original completion element. -/
theorem spatial_mass_hardy (X : E3) (z0 : ℝ) :
    (∫⁻ x in {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖},
      ‖realize X ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ₑ ^ 2 /
        ENNReal.ofReal (‖x‖ ^ 2)) ≤
      ∫⁻ y, ‖hardyPart (X : SliceJetL2) y‖ₑ ^ 2 ∂spatialMeasure := by
  have htransport := (PiLp.volume_preserving_equiv (Fin 3)).setLIntegral_comp_preimage_emb
    (EuclideanSpace.measurableEquiv (Fin 3)).measurableEmbedding
    (fun y => ‖hardyPart (X : SliceJetL2) y‖ₑ ^ 2) KWA3SliceCore.spatialH
  change (∫⁻ x in {x : Space | 0 < x 2},
      ‖hardyPart (X : SliceJetL2) ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ₑ ^ 2) =
      (∫⁻ y, ‖hardyPart (X : SliceJetL2) y‖ₑ ^ 2 ∂spatialMeasure) at htransport
  rw [← htransport]
  exact (lintegral_mono (hardy_pointwise X)).trans
    (lintegral_mono' (Measure.restrict_mono (fun x hx => hx.1) le_rfl) le_rfl)

/-- The frozen arbitrary-original-X, arbitrary-height consumer statement. -/
theorem cylinder_polar_mass_hardy1163 (X : E3) (z0 : ℝ) :
    ((∫⁻ z in Ioi z0, ∫⁻ p : Sphere, ‖cylinder X z p‖ₑ ^ 2 ∂area) =
      (1 / 4 : ENNReal) *
        ∫⁻ x in {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖},
          ‖realize X ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ₑ ^ 2 /
            ENNReal.ofReal (‖x‖ ^ 2)) ∧
    ((∫⁻ z in Ioi z0, ∫⁻ p : Sphere, ‖cylinder X z p‖ₑ ^ 2 ∂area) ≤
      (1 / 4 : ENNReal) *
        ∫⁻ y, ‖hardyPart (X : SliceJetL2) y‖ₑ ^ 2 ∂spatialMeasure) := by
  let F : Space → ℝ≥0∞ := fun x =>
    ‖realize X ((WithLp.equiv 2 (Fin 3 → ℝ)) x)‖ₑ ^ 2
  have hh : Measurable (fun y => hardyPart (X : SliceJetL2) y) :=
    (Lp.stronglyMeasurable _).measurable
  have hv : Measurable (realize X) := (measurable_pi_apply 2).smul hh
  have hF : Measurable F :=
    (hv.comp (EuclideanSpace.measurableEquiv (Fin 3)).measurable).enorm.pow_const 2
  have hjoint : Measurable (fun q : ℝ × Sphere =>
      ENNReal.ofReal (Real.exp q.1) * F (Real.exp q.1 • q.2.val)) :=
    (Real.continuous_exp.measurable.comp measurable_fst).ennreal_ofReal.mul
      (hF.comp (by fun_prop))
  have hmass :
      (∫⁻ z in Ioi z0, ∫⁻ p : Sphere, ‖cylinder X z p‖ₑ ^ 2 ∂area) =
      (1 / 4 : ℝ≥0∞) *
        ∫⁻ x in {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖},
          F x / ENNReal.ofReal (‖x‖ ^ 2) := by
    calc
      (∫⁻ z in Ioi z0, ∫⁻ p : Sphere, ‖cylinder X z p‖ₑ ^ 2 ∂area) =
          ∫⁻ z in Ioi z0, (1 / 4 : ℝ≥0∞) *
            ∫⁻ p : Sphere, ENNReal.ofReal (Real.exp z) * F (Real.exp z • p.val) ∂area := by
        apply lintegral_congr
        intro z
        rw [← lintegral_const_mul' _ _ (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ⊤)]
        apply lintegral_congr
        intro p
        simpa only [mul_assoc] using cylinder_enorm_sq X z p
      _ = (1 / 4 : ℝ≥0∞) * ∫⁻ z in Ioi z0, ∫⁻ p : Sphere,
            ENNReal.ofReal (Real.exp z) * F (Real.exp z • p.val) ∂area :=
        lintegral_const_mul' _ _ (by norm_num)
      _ = (1 / 4 : ℝ≥0∞) * ∫⁻ p : Sphere, ∫⁻ z in Ioi z0,
            ENNReal.ofReal (Real.exp z) * F (Real.exp z • p.val) ∂volume ∂area := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
      _ = (1 / 4 : ℝ≥0∞) * ∫⁻ p : Sphere, ∫⁻ r in Ioi (Real.exp z0),
            F (r • p.val) ∂volume ∂area := by
        congr 1
        apply lintegral_congr
        intro p
        exact (lintegral_exp_substitution z0 (fun r => F (r • p.val))).symm
      _ = _ := by rw [upper_exterior_weighted_polar _ (Real.exp_pos z0) F hF]
  refine ⟨hmass, ?_⟩
  rw [hmass]
  exact mul_le_mul_left' (spatial_mass_hardy X z0) _

end KerRealCylinderPolarMass1163
