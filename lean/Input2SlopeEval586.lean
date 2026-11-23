import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Input2SlopeEval586

set_option maxHeartbeats 800000 in
theorem log_cutoff_fderiv_eval (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (h1 : ∀ t : ℝ, 1 ≤ t → deriv Real.smoothTransition t = 0)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (hs : Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2) :
    fderiv ℝ (χ j) x ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)) =
      deriv Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        ((if i = 2 then 0 else x i) / (((j : ℝ) + 1) * (x 0 ^ 2 + x 1 ^ 2))) := by
  let J : ℝ := (j : ℝ) + 1
  let s : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => y 0 ^ 2 + y 1 ^ 2
  let a := fun y => (Real.log (s y) + 4 * J) / (2 * J)
  let c := fun y => 2 * Real.exp (4 * J) * s y - 1
  let e : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hpos : 0 < s x := lt_of_lt_of_le (Real.exp_pos _) hs
  have hc : 1 ≤ c x := by
    have hm := mul_le_mul_of_nonneg_left hs (le_of_lt (Real.exp_pos (4 * J)))
    have he : Real.exp (4 * J) * Real.exp (-(4 * J)) = 1 := by
      rw [← Real.exp_add]; simp
    change Real.exp (4 * J) * Real.exp (-(4 * J)) ≤ Real.exp (4 * J) * s x at hm
    rw [he] at hm
    dsimp [c]; nlinarith
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := x)
  have hdS : HasFDerivAt s
      (x 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
       x 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
       (x 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
        x 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)) x := by
    simpa only [s, pow_two] using (hp0.mul hp0).add (hp1.mul hp1)
  have hdA := ((hdS.log hpos.ne').add_const (4 * J)).mul_const ((2 * J)⁻¹)
  have hdC := (hdS.const_mul (2 * Real.exp (4 * J))).sub_const 1
  have ht : ∀ t : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    fun t => ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd := ((ht (a x)).comp_hasFDerivAt x hdA).mul
    ((ht (c x)).comp_hasFDerivAt x hdC)
  have hfun : χ j = fun y => Real.smoothTransition (a y) * Real.smoothTransition (c y) :=
    funext (hχ j)
  rw [hfun]
  have hder := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L e) hd.fderiv
  have hone := h1 (c x) hc
  have hDs :
      (x 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
       x 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
       (x 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
        x 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)) e =
      2 * (if i = 2 then 0 else x i) := by
    fin_cases i <;>
      simp [e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        EuclideanSpace.proj, PiLp.proj_apply, WithLp.equiv_symm_pi_apply,
        Pi.single_apply] <;> ring
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hDs
  simp only [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hder
  rw [hone, Real.smoothTransition.one_of_one_le hc] at hder
  simp only [zero_mul, mul_zero, zero_add, one_mul] at hder
  change fderiv ℝ (fun y => Real.smoothTransition (a y) *
    Real.smoothTransition (c y)) x e = _
  rw [hder]
  simp only [hDs]
  change deriv Real.smoothTransition (a x) *
      ((2 * J)⁻¹ * ((s x)⁻¹ * (2 * (if i = 2 then 0 else x i)))) =
    deriv Real.smoothTransition (a x) *
      ((if i = 2 then 0 else x i) / (J * s x))
  field_simp
  <;> ring


end Input2SlopeEval586
