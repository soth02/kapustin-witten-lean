import Input1StepBSectors
import Input1StepAConeRows
import SourceChecks717
import Mathlib.Analysis.Calculus.ContDiff.RCLike
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Input1StepBSectors Input1UpperGraphGeometry1547
open scoped ContDiff
namespace Input1Case2Quotient

noncomputable def horizontal (x : Space) : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
def phi (x : Space) : ℂ := -(horizontal x)^2 / ((2 * x 2 * modelQ x : ℝ) : ℂ)
def factor (x : Space) : ℂ := ((-2 * modelQ x : ℝ) : ℂ) / (horizontal x)^2
def quotient (psi : Space → V) (x : Space) : ℂ := (x 2 : ℂ) * factor x * (sector2 (psi x)).2.2

private def coord (r : Fin 8) (j : Fin 3) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (r,j))
private def oCoord (j : Fin 3) : V →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (coord 4 j - Complex.I • coord 5 j)
def amplitude : V →L[ℝ] ℂ := (2:ℂ)⁻¹ • (oCoord 0 + Complex.I • oCoord 1)
theorem amplitude_eq (v : V) : amplitude v = (sector2 v).2.2 := by
  simp only [amplitude, oCoord, coord, sector2, plus, o, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, div_eq_mul_inv]
  have proj (k : Fin 8 × Fin 3) : (EuclideanSpace.proj k) v = v k := rfl
  simp only [proj]
  ring

/-- The complex scalar of the actual model field a₁−i a₂ along σ₁ is its e₊ coefficient. -/
theorem phi_model (x : Space) : phi x = (modelHiggs x 0 0 : ℂ) - Complex.I * (modelHiggs x 1 0 : ℂ) := by
  simp [phi, horizontal, modelHiggs, sigma, Fin.ext_iff, smul_eq_mul, div_eq_mul_inv]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem recover_off_axis (psi : Space → V) (x : Space) (ht : 0 < x 2) (hz : horizontal x ≠ 0) :
    phi x * quotient psi x = (sector2 (psi x)).2.2 := by
  have hQ : modelQ x ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
  unfold phi quotient factor
  push_cast
  field_simp [hz, ht.ne', hQ]
  ring

private theorem smooth_horizontal : ContDiff ℝ ∞ horizontal :=
  (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 3)).contDiff).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 3)).contDiff))
private theorem smooth_Q : ContDiff ℝ ∞ modelQ :=
  (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff.pow 2)).add
    (contDiff_const.mul ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.pow 2))

theorem factor_smooth (x : Space) (hx : horizontal x ≠ 0) : ContDiffAt ℝ ∞ factor x := by
  have hn : ContDiffAt ℝ ∞ (fun y : Space => ((-2 * modelQ y : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul smooth_Q)).contDiffAt
  have hi : ContDiffAt ℂ ∞ (fun z : ℂ => z⁻¹) ((horizontal x)^2) :=
    contDiffAt_id.inv (pow_ne_zero 2 hx)
  have hir : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) ((horizontal x)^2) := hi.restrict_scalars ℝ
  simpa only [factor, div_eq_mul_inv] using hn.mul (hir.comp x (smooth_horizontal.pow 2).contDiffAt)

theorem horizontal_sq (p : Sphere) : ‖horizontal p.val‖^2 = 1 - (tau p)^2 := by
  have h := modelQ_on_sphere p
  unfold modelQ Q2 tau at h
  rw [← Complex.normSq_eq_norm_sq]
  simp [horizontal, Complex.normSq_apply, tau]
  linarith

theorem collar_factor_le (p : Sphere) (hp : 0 < tau p) (hc : tau p ≤ 1/2) :
    ‖factor p.val‖ ≤ 4 := by
  have hQ := Q2_pos p
  have ht : (tau p)^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1/2+tau p by linarith)]
  have hd : 0 < 1-(tau p)^2 := by linarith
  rw [factor, norm_div, norm_pow, horizontal_sq, Complex.norm_real, Real.norm_eq_abs,
    modelQ_on_sphere, abs_of_nonpos (by nlinarith : -2 * Q2 p ≤ 0), div_le_iff₀ hd]
  unfold Q2
  linarith

/-- An original L² representative gives the weighted L² bound for the quotient up to the equator. -/
theorem collar_hardy (lambda : ℝ) (H : E → V) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2}) :
    IntegrableOn (fun p : Sphere => ‖quotient (Input1SameClass.cone lambda H) p.val‖^2 / (tau p)^2)
      {p : Sphere | tau p ≤ 1/2} area := by
  let g := fun p : Sphere => Input1SameClass.cone lambda H p.val
  have cg : ContinuousOn g upper := hs.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have mf : Measurable (fun p : Sphere => factor p.val) :=
    (((Complex.ofRealCLM.continuous.comp (continuous_const.mul smooth_Q.continuous)).measurable.div
      (smooth_horizontal.continuous.measurable.pow_const 2)).comp continuous_subtype_val.measurable)
  have mq : AEStronglyMeasurable (fun p : Sphere => quotient (Input1SameClass.cone lambda H) p.val) area := by
    simp only [quotient, ← amplitude_eq]
    exact (((Complex.ofRealCLM.continuous.comp continuous_tau).aestronglyMeasurable).mul
      mf.aestronglyMeasurable).mul (amplitude.continuous.comp_continuousOn cg |>.aestronglyMeasurable upper_open.measurableSet)
  have hm := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  apply ((hm.const_mul ((4*‖amplitude‖)^2)).restrict).mono'
    (by simpa only [div_eq_mul_inv] using ((mq.norm.pow 2).mul (continuous_tau.measurable.pow_const 2).inv.aestronglyMeasurable).restrict)
  have hcset : MeasurableSet {p : Sphere | tau p ≤ 1/2} := isClosed_le continuous_tau continuous_const |>.measurableSet
  have hu : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  filter_upwards [ae_restrict_mem hcset, ae_restrict_of_ae hu, ae_restrict_of_ae hae] with p hc hp he
  have ht : 0 < tau p := hp
  have hh : ‖g p‖^2 = ‖f0 p‖^2 := by
    have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    simp only [g, Input1SameClass.cone, hn, Real.one_rpow, inv_one, one_smul, he, diskCoordinates]
    exact Input1FrameEnergy039.Uinv_norm_sq p _
  have hA := amplitude.le_opNorm (g p)
  have hx : ‖factor p.val‖ * ‖amplitude (g p)‖ ≤ (4 * ‖amplitude‖) * ‖g p‖ := by
    calc
      _ ≤ 4 * (‖amplitude‖ * ‖g p‖) := mul_le_mul (collar_factor_le p ht hc) hA (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  change ‖‖quotient (Input1SameClass.cone lambda H) p.val‖ ^ 2 / tau p ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [quotient, ← amplitude_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show |p.val 2| = tau p from abs_of_pos ht]
  rw [show tau p * ‖factor p.val‖ * ‖amplitude (Input1SameClass.cone lambda H p.val)‖ =
    tau p * (‖factor p.val‖ * ‖amplitude (g p)‖) by dsimp [g]; ring, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne'), ← hh, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx 2

end Input1Case2Quotient
#print axioms Input1Case2Quotient.phi_model
#print axioms Input1Case2Quotient.collar_hardy
