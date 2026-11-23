import Input2AngularTables

set_option autoImplicit false
noncomputable section
open Input2AngularForm
namespace Input2AngularGauge
abbrev Coeff := Fin 4 → M

noncomputable def polynomial (c0 c1 c2 c3 b : ℝ) : ℝ := c0+c1*b^2+c2*b^4+c3*b^6
noncomputable def derivative (c0 c1 c2 c3 b : ℝ) : ℝ :=
  c0*(1-3*b^2) + c1*(3*b^2-5*b^4) + c2*(5*b^4-7*b^6) + c3*(7*b^6-9*b^8)

noncomputable def G (C : Coeff) (b : ℝ) : M := fun i j =>
  polynomial (C 0 i j) (C 1 i j) (C 2 i j) (C 3 i j) b

noncomputable def Hp (C : Coeff) (b : ℝ) : M := fun i j =>
  derivative (C 0 i j) (C 1 i j) (C 2 i j) (C 3 i j) b

theorem scalar_derivative (c0 c1 c2 c3 b : ℝ) :
    HasDerivAt (fun t => (t*(1-t^2))*polynomial c0 c1 c2 c3 t) (derivative c0 c1 c2 c3 b) b := by
  have h := hasDerivAt_id b
  have g := (((hasDerivAt_const b c0).add ((h.pow 2).const_mul c1)).add
    ((h.pow 4).const_mul c2)).add ((h.pow 6).const_mul c3)
  have hd := (h.mul ((hasDerivAt_const b (1:ℝ)).sub (h.pow 2))).mul g
  convert hd using 1
  dsimp [polynomial,derivative]
  ring

theorem scalar_continuous (c0 c1 c2 c3 : ℝ) : Continuous (derivative c0 c1 c2 c3) := by
  unfold derivative; fun_prop

theorem symmetric_hp (C : Coeff) (hC : ∀ h i j, C h i j = C h j i) (b : ℝ) :
    (Hp C b).transpose = Hp C b := by
  ext i j
  change derivative _ _ _ _ b = derivative _ _ _ _ b
  rw [hC 0 j i,hC 1 j i,hC 2 j i,hC 3 j i]

end Input2AngularGauge
