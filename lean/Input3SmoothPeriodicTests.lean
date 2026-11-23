import Input3PeriodicCubeFTC
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set CubeOrthogonality1160 Input3PeriodicCubeFTC
open scoped ContDiff BigOperators

namespace Input3SmoothPeriodicTests

/-- The test expansion uses the conjugate characters, so its coefficients
are extracted with the positive character and the normalized cube integral. -/
noncomputable def coefficient (f : Space → ℂ) (n : Lattice) : ℂ :=
  (1/216 : ℂ) * ∫ x in Q 3, phase 3 n x * f x

noncomputable def heightDerivative (F : ℝ × Space → ℂ) (p : ℝ × Space) : ℂ :=
  fderiv ℝ F p (1,0)

noncomputable def frequency (n : Lattice) (j : Fin 3) : ℂ :=
  Complex.I * ((Real.pi * (n j : ℝ) / 3 : ℝ) : ℂ)

theorem phase_shift (n : Lattice) (x : Space) (j : Fin 3) (t : ℝ) :
    phase 3 n (x + Pi.single j t) = phase 3 n x * Complex.exp (frequency n j * (t:ℂ)) := by
  rw [phase,phase, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  congr 1
  have hh (i : Fin 3) : ((Pi.single j t : Space) i : ℂ) =
      if i = j then (t:ℂ) else 0 := by by_cases h : i = j <;> simp [Pi.single_apply,h]
  simp only [hh,mul_ite,mul_zero,Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [frequency,mul_assoc]

theorem period_phase (n : Lattice) : Periodic (phase 3 n) := by
  intro x j
  rw [phase_shift]
  have hw : frequency n j * ((6:ℝ):ℂ) = (n j : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold frequency
    push_cast
    ring
  rw [hw,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem smooth_phase (n : Lattice) : ContDiff ℝ ∞ (phase 3 n) := by
  unfold phase
  exact (contDiff_const.mul (ContDiff.sum (fun i _ => contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))))).cexp

theorem pd_phase (n : Lattice) (j : Fin 3) (x : Space) :
    pd j (phase 3 n) x = frequency n j * phase 3 n x := by
  let e : ℝ →L[ℝ] Space := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) j
  have hline : HasDerivAt (fun t : ℝ => x + Pi.single j t) (Pi.single j 1) 0 :=
    (e.hasFDerivAt.hasDerivAt).const_add x
  have hg := ((smooth_phase n).differentiable (by simp) x).hasFDerivAt
  have hg' := hg.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hS : HasDerivAt (fun t : ℝ => phase 3 n x * Complex.exp (frequency n j * (t : ℂ)))
      (phase 3 n x * frequency n j) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).ofReal_comp.const_mul (frequency n j)).cexp.const_mul (phase 3 n x))
  simp only [Function.comp_def,phase_shift] at hg'
  simpa [pd,mul_comm] using hg'.unique hS

theorem coefficient_pd {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (n : Lattice) (j : Fin 3) :
    coefficient (pd j f) n = -frequency n j * coefficient f n := by
  have hz := integral_partial_zero j ((smooth_phase n).mul hf)
    (fun x i => by change phase 3 n _ * f _ = _; rw [period_phase n x i,hp x i])
  have he (x : Space) : pd j (fun z => phase 3 n z * f z) x =
      frequency n j * (phase 3 n x * f x) + phase 3 n x * pd j f x := by
    have h := (((smooth_phase n).differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    unfold pd
    rw [h]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [show (fderiv ℝ (phase 3 n) x) (Pi.single j 1) = _ from pd_phase n j x]
    ring
  change ∫ x in Q 3, pd j (fun z => phase 3 n z * f z) x = 0 at hz
  simp only [he] at hz
  rw [integral_add (integrableOn_Q_of_continuous 3
    (continuous_const.mul ((continuous_phase 3 n).mul hf.continuous)))
    (integrableOn_Q_of_continuous 3 ((continuous_phase 3 n).mul (smooth_partial j hf).continuous)),
    integral_const_mul] at hz
  unfold coefficient
  linear_combination (1/216 : ℂ) * hz

end Input3SmoothPeriodicTests
