import Input1Case3First
import Input1OriginalPoleBounds
import Input1QuotientMass
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Input1Case3Rows Input1Case23Vertical Input1Case2Quotient Input1Case2Gauge Input1UpperGraphGeometry1547
open scoped ContDiff Topology
namespace Input1Case3Data

private def L : V →L[ℝ] ℂ := (2:ℂ)⁻¹ • middleAmplitude

theorem factorization (psi : Space → V) (x : Space) :
    qfun psi x = (x 2 : ℂ) * factor x * L (psi x) := by
  simp only [qfun,M,z2,O,factor,L,ContinuousLinearMap.smul_apply,smul_eq_mul,middleAmplitude_eq]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem measurable (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2}) :
    AEStronglyMeasurable (fun p : Sphere => qfun psi p.val) area := by
  let g := fun p : Sphere => psi p.val
  have cg : ContinuousOn g upper := hs.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have mg : AEMeasurable (fun p : Sphere => middleAmplitude (g p)) area :=
    (middleAmplitude.continuous.comp_continuousOn cg |>.aestronglyMeasurable upper_open.measurableSet).aemeasurable
  have mM : Continuous (fun p : Sphere => M p.val) := M_smooth.continuous.comp continuous_subtype_val
  have mz : Continuous (fun p : Sphere => (2:ℂ) * (horizontal p.val)^2) :=
    continuous_const.mul ((z_smooth.continuous.comp continuous_subtype_val).pow 2)
  change AEStronglyMeasurable (fun p : Sphere => (M p.val * O (psi p.val))/(2*(horizontal p.val)^2)) area
  simp only [O,← middleAmplitude_eq]
  exact ((mM.aemeasurable.mul mg).div mz.aemeasurable).aestronglyMeasurable

theorem homogeneous (lambda : ℝ) (H : E → V) (c : ℝ) (hc : 0 < c) (x : Space) :
    qfun (Input1SameClass.cone lambda H) (c • x) = c ^ (-(lambda-1)) • qfun (Input1SameClass.cone lambda H) x := by
  have hZ : horizontal (c • x) = (c:ℂ)*horizontal x := by
    simp [horizontal,PiLp.smul_apply,smul_eq_mul]
    ring
  have hQ : modelQ (c • x) = c^2*modelQ x := by
    simp [modelQ,PiLp.smul_apply,smul_eq_mul]
    ring
  have hF : factor (c • x) = factor x := by
    simp only [factor,hQ,hZ,mul_pow]
    push_cast
    have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    by_cases hz : horizontal x = 0
    · simp [hz]
    · field_simp [hn,hz]
      ring
  simp only [factorization,Input1StepAConeRows.cone_scaling lambda H c hc,map_smul,hF]
  rw [show -(lambda-1) = 1+(-lambda) by ring, Real.rpow_add hc, Real.rpow_one]
  simp [PiLp.smul_apply,Complex.real_smul,smul_eq_mul]
  ring

theorem smooth_at (psi : Space → V) (q : Space) (hd : ContDiffAt ℝ ∞ psi q) (hz : horizontal q ≠ 0) :
    ContDiffAt ℝ ∞ (qfun psi) q := by
  change ContDiffAt ℝ ∞ (fun x => qfun psi x) q
  simp_rw [factorization]
  exact (((Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3))).contDiff.contDiffAt).mul
    (factor_smooth q hz)).mul (L.contDiff.contDiffAt.comp q hd)

theorem pole (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (zeta : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 zeta) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 Input1QuotientIntegrability.north,
      ‖qfun (Input1SameClass.cone lambda H) p.val‖ ≤ C := by
  let psi := Input1SameClass.cone lambda H
  obtain ⟨K,hK0,hK⟩ := (Input1OriginalPoleBounds.bounds lambda hl hu zeta f0 hf hclass H hae hs hXi).2
  have tt : Tendsto (fun p : Sphere => p.val) (𝓝 Input1QuotientIntegrability.north) (𝓝 (sigma 2)) := continuous_subtype_val.continuousAt
  have hh : ∀ᶠ p : Sphere in 𝓝 Input1QuotientIntegrability.north, p ∈ upper :=
    upper_open.mem_nhds (by change 0 < (sigma 2) 2; simp [sigma])
  have cm : Continuous (fun p : Sphere => ‖M p.val / 2‖) :=
    ((M_smooth.continuous.comp continuous_subtype_val).div_const _).norm
  let C := ‖M (sigma 2)/2‖+1
  have bM : ∀ᶠ p : Sphere in 𝓝 Input1QuotientIntegrability.north, ‖M p.val / 2‖ < C :=
    cm.continuousAt (Iio_mem_nhds (by dsimp [C,Input1QuotientIntegrability.north]; linarith))
  refine ⟨C*K,?_⟩
  filter_upwards [tt.eventually hK,hh,bM] with p hp hpu hb
  have eq : qfun psi p.val = (M p.val/2) * (Input1Case23Numerators.W3 psi p.val / horizontal p.val^2) := by
    simp only [qfun,Input1Case23Numerators.W3,O,z2,div_eq_mul_inv,mul_inv_rev]
    ring
  change ‖qfun psi p.val‖ ≤ _
  rw [eq,norm_mul]
  exact mul_le_mul hb.le (hp p rfl hpu) (norm_nonneg _) ((norm_nonneg _).trans hb.le)

theorem collar_hardy (lambda : ℝ) (H : E → V) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2}) :
    IntegrableOn (fun p : Sphere => ‖qfun (Input1SameClass.cone lambda H) p.val‖^2 / (tau p)^2)
      {p : Sphere | tau p ≤ 1/2} area := by
  let g := fun p : Sphere => Input1SameClass.cone lambda H p.val
  have mq := measurable (Input1SameClass.cone lambda H) hs
  have hm := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  apply ((hm.const_mul ((4*‖L‖)^2)).restrict).mono'
    (by simpa only [div_eq_mul_inv] using ((mq.norm.pow 2).mul (continuous_tau.measurable.pow_const 2).inv.aestronglyMeasurable).restrict)
  have hcset : MeasurableSet {p : Sphere | tau p ≤ 1/2} := isClosed_le continuous_tau continuous_const |>.measurableSet
  have hu : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  filter_upwards [ae_restrict_mem hcset, ae_restrict_of_ae hu, ae_restrict_of_ae hae] with p hc hp he
  have ht : 0 < tau p := hp
  have hh : ‖g p‖^2 = ‖f0 p‖^2 := by
    have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    simp only [g, Input1SameClass.cone, hn, Real.one_rpow, inv_one, one_smul, he, diskCoordinates]
    exact Input1FrameEnergy039.Uinv_norm_sq p _
  have hA := L.le_opNorm (g p)
  have hx : ‖factor p.val‖ * ‖L (g p)‖ ≤ (4 * ‖L‖) * ‖g p‖ := by
    calc
      _ ≤ 4 * (‖L‖ * ‖g p‖) := mul_le_mul (collar_factor_le p ht hc) hA (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  change ‖‖qfun (Input1SameClass.cone lambda H) p.val‖ ^ 2 / tau p ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [factorization, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show |p.val 2| = tau p from abs_of_pos ht]
  rw [show tau p * ‖factor p.val‖ * ‖L (Input1SameClass.cone lambda H p.val)‖ =
    tau p * (‖factor p.val‖ * ‖L (g p)‖) by dsimp [g]; ring, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne'), ← hh, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx 2

end Input1Case3Data
#print axioms Input1Case3Data.pole
#print axioms Input1Case3Data.collar_hardy
