import Input3AllPeriodChartSeparation
import Input3VectorCubeFTC
import Input3TangentIntegration
import Input3AllPeriodSymbol

open Set MeasureTheory CubeOrthogonality1160
open Input3PeriodicCubeFTC (pd)
open Input3PhysicalKernel (pt pt_slab)
open KWTargetPerturbation KWFmu370 KWMW268 KWGraph545
open Input3SourceModes (coord)
open Input3ModeCommutation (slot)
open Input3OriginalProjectors (band)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

private theorem fixed_partial {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x j, f (x+Pi.single j (6:ℝ))=f x) (n : Label) (j : Fin 3) :
    Input3SmoothPeriodicTests.coefficient (pd j f) n =
      -Input3SmoothPeriodicTests.frequency n j * Input3SmoothPeriodicTests.coefficient f n := by
  have hsmooth : ContDiff ℝ 1 (phase 3 n) := (Input3SmoothPeriodicTests.smooth_phase n).of_le (by simp)
  have hz := Input3ModeCommutation.integral_partial_zero j (hsmooth.mul hf)
    (fun x i => by change phase 3 n _ * f _ = _; rw [Input3SmoothPeriodicTests.period_phase n x i,hp x i])
  have he (x : Space) : fderiv ℝ (fun z => phase 3 n z*f z) x (Pi.single j 1) =
      Input3SmoothPeriodicTests.frequency n j * (phase 3 n x*f x) + phase 3 n x * pd j f x := by
    have h := (((Input3SmoothPeriodicTests.smooth_phase n).differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable le_rfl x).hasFDerivAt).fderiv
    rw [h]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [show fderiv ℝ (phase 3 n) x (Pi.single j 1) = _ from Input3SmoothPeriodicTests.pd_phase n j x]
    unfold pd
    ring
  simp_rw [he] at hz
  have hd : Continuous (pd j f) := (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  rw [integral_add (integrableOn_Q_of_continuous 3
    (continuous_const.mul ((continuous_phase 3 n).mul hf.continuous)))
    (integrableOn_Q_of_continuous 3 ((continuous_phase 3 n).mul hd)),integral_const_mul] at hz
  unfold Input3SmoothPeriodicTests.coefficient
  linear_combination (1/216:ℂ)*hz

theorem coefficient_partial {a : ℝ} (ha : 0<a) {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x j, f (x+Pi.single j (2*a))=f x) (n : Label) (j : Fin 3) :
    coefficient a (pd j f) n =
      -(Complex.I*((Real.pi*(n j:ℝ)/a:ℝ):ℂ))*coefficient a f n := by
  let b : ℝ := a/3
  let g : Space → ℂ := fun x => f (b • x)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.smul contDiff_id)
  have hd (x : Space) : pd j g x = (b:ℂ) * pd j f (b • x) := by
    have h := ((hf.differentiable le_rfl (b • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul b)).fderiv
    change (fderiv ℝ (f ∘ HSMul.hSMul b) x) _ = _
    rw [h]
    simp [pd,Complex.real_smul]
  have h0 := fixed_partial hg (scaled_periodic hp) n j
  have hd0 : Input3SmoothPeriodicTests.coefficient (pd j g) n = (b:ℂ)*coefficient a (pd j f) n := by
    rw [← coefficient_scaled ha (pd j f)]
    unfold Input3SmoothPeriodicTests.coefficient
    simp only [hd]
    simp_rw [show ∀ x : Space, phase 3 n x * ((b:ℂ)*pd j f (b • x)) =
        (b:ℂ)*(phase 3 n x*pd j f (b • x)) from fun x => by ring]
    rw [integral_const_mul]
    ring
  rw [hd0,show Input3SmoothPeriodicTests.coefficient g n = coefficient a f n from coefficient_scaled ha f n] at h0
  have hb : (b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (div_pos ha (by norm_num)).ne'
  apply mul_left_cancel₀ hb
  rw [h0]
  unfold Input3SmoothPeriodicTests.frequency b
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  ring

/-- Fourier extraction of the actual Cartesian tangential derivative on every corrected
periodic chart. A positive extracting character gives the negative imaginary multiplier. -/
theorem tangent_extraction (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hp : PeriodicInterior k U) {s : ℝ} (hs : s ∈ band) (l : Fin 24) (n : Label) (j : Fin 3) :
    chartCoefficient k (slot U j.castSucc) s l n =
      -(Complex.I*(Input3AllPeriod.frequency k n j:ℂ))*chartCoefficient k U s l n := by
  let f : Space → ℂ := fun x => coord l (U (pt x s))
  have hf : ContDiff ℝ 1 f := (coord l).contDiff.comp (Input3ModeCommutation.slice_smooth U hU hs)
  have hd (x : Space) : pd j f x = coord l (slot U j.castSucc (pt x s)) := by
    have h₁ := (hf.differentiable le_rfl x).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
      (((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single j (1:ℝ) : Space)).const_add x) (by simp)
    have h₂ := (coord l).hasFDerivAt.comp_hasDerivAt (0:ℝ) (Input3ModeCommutation.shifted_deriv U hU x hs j)
    simpa only [Function.comp_def,one_smul,pd,f] using h₁.unique h₂
  have H := coefficient_partial (a_pos k) hf (periodic_slice hp hs l) n j
  rw [show pd j f = _ from funext hd] at H
  exact H

end Input3AllPeriodSeparation
