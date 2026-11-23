import Input1Case1Current
import Input1StepBSectors
import Input1StepAConeRows
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1StepBSectors
open Input1Case1Current
open scoped ENNReal ContDiff
namespace Input1Case1Source

private def coord (r : Fin 8) (j : Fin 3) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (r,j))
private def pair (r s : Fin 8) (j : Fin 3) : V →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (coord r j + Complex.I • coord s j)
def coeff (r s : Fin 8) : V →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (pair r s 0 + Complex.I • pair r s 1)

private theorem coeff_apply (r s : Fin 8) (v : V) :
    coeff r s v = plus (fun j => ((v (r,j) : ℂ) + Complex.I * (v (s,j) : ℂ))/2) := by
  simp only [coeff, pair, coord, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, plus, div_eq_mul_inv]
  have proj (k : Fin 8 × Fin 3) : (EuclideanSpace.proj k) v = v k := rfl
  simp only [proj]
  ring

theorem left_eq (v : V) : coeff 0 1 v = (sector1 v).1 := coeff_apply 0 1 v
theorem right_eq (v : V) : coeff 6 3 v = (sector1 v).2 := coeff_apply 6 3 v

theorem mass_le (v : V) : mass ((sector1 v).1) ((sector1 v).2) ≤
    (‖coeff 0 1‖^2 + ‖coeff 6 3‖^2) * ‖v‖^2 := by
  simp only [mass, Complex.normSq_eq_norm_sq, ← left_eq, ← right_eq, add_mul]
  have h (a : V →L[ℝ] ℂ) : ‖a v‖^2 ≤ ‖a‖^2 * ‖v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2
  exact add_le_add (h _) (h _)

/-- The actual first-sector trace of the original disk class has finite Hardy mass. -/
theorem hardy (lambda : ℝ) (z : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 z) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2}) :
    Integrable (fun p : Sphere =>
      mass (sector1 (Input1SameClass.cone lambda H p.val)).1
        (sector1 (Input1SameClass.cone lambda H p.val)).2 / (tau p)^2) area := by
  let g := fun p : Sphere => Input1SameClass.cone lambda H p.val
  have cg : ContinuousOn g upper := hs.continuousOn.comp continuous_subtype_val.continuousOn
    (fun _ hp => hp)
  have wg : Integrable (fun p => ‖(tau p)⁻¹ • g p‖^2) area := by
    refine ⟨(continuous_tau.measurable.inv.aestronglyMeasurable.smul
      (cg.aestronglyMeasurable upper_open.measurableSet)).norm.pow 2, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _)).mpr
    apply lt_of_le_of_lt _ (show ENNReal.ofReal (4*‖z‖^2) < ⊤ from ENNReal.ofReal_lt_top)
    apply le_trans _ (Input1HardySlot072Consumer.hardy_framed z f0 hf hclass H hae)
    apply lintegral_mono
    intro p
    have hu : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    simp only [g, Input1SameClass.cone, hu, Real.one_rpow, inv_one, one_smul, diskCoordinates, le_refl]
  let K := ‖coeff 0 1‖^2 + ‖coeff 6 3‖^2
  have cm : ContinuousOn (fun p => mass (sector1 (g p)).1 (sector1 (g p)).2) upper := by
    simp only [mass, ← left_eq, ← right_eq]
    exact (Complex.continuous_normSq.comp_continuousOn ((coeff 0 1).continuous.comp_continuousOn cg)).add
      (Complex.continuous_normSq.comp_continuousOn ((coeff 6 3).continuous.comp_continuousOn cg))
  have cmw := cm.div (continuous_tau.continuousOn.pow 2)
    (fun p (hp : p ∈ upper) => pow_ne_zero 2 (ne_of_gt (show 0 < tau p from hp)))
  apply (wg.const_mul K).mono' (cmw.aestronglyMeasurable upper_open.measurableSet)
  apply ae_of_all area
  intro p
  change ‖mass (sector1 (g p)).1 (sector1 (g p)).2 / tau p ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mass_nonneg _ _) (sq_nonneg _)),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hb := div_le_div_of_nonneg_right (mass_le (g p)) (sq_nonneg (tau p))
  exact hb.trans_eq (by simp only [K, inv_pow, div_eq_mul_inv]; ring)

end Input1Case1Source
#print axioms Input1Case1Source.hardy
