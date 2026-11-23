import Input3EulerDerivatives
open GmOffDiagSym159 Input3EulerColumns Input3EulerCorrection
set_option autoImplicit false
noncomputable section
namespace Input3RadialCenter

noncomputable def center (p q : Bool) (a : ℕ) (x z r : ℝ) : ℝ :=
  if r*x≤1 then (z/x)^a*(if p=false ∧ q=true then -1 else 0) else 0

noncomputable def mass (x z r : ℝ) :=
  (z/x)*(r*x)*(1+r*x)^3*Real.exp (-(r*x)/4)

theorem zero {p q : Bool} (h : ¬ (p=false ∧ q=true)) (a : ℕ) (x z r : ℝ) :
    center p q a x z r=0 := by simp [center,h]

theorem all_jets :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z r : ℝ,
      0<z → 2*z≤x → x≤4 → 1<r →
      ∀ k : ℕ, k≤2 →
      |iteratedDeriv k (fun t => F p q a x z t-center p q a x z r) r|≤C*mass x z r*(r⁻¹)^k := by
  obtain ⟨A,hA,H⟩ := Input3EulerDerivatives.jets
  let C := 11+Input3LowOuter.C*Real.exp 1+A
  have hR := Input3LowOuter.Cpos
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro p q a ha x z r hz hzx hx4 hr k hk
  have hx : 0<x := by linarith
  have hr0 : 0<r := by linarith
  have hu := mul_pos hr0 hx
  have ht := div_pos hz hx
  have hm : 0≤mass x z r := by dsimp [mass]; positivity
  by_cases h : k=0
  · subst k
    simp only [iteratedDeriv_zero,pow_zero,mul_one]
    by_cases hux : r*x≤1
    · rw [center,if_pos hux]
      have he := Input3LowOuter.residual p q a ha x z r hz (by linarith) hux hr.le
      have hE : 1≤Real.exp 1*Real.exp (-(r*x)/4) := by rw [←Real.exp_add]; apply Real.one_le_exp_iff.2; linarith
      have hp : 1≤(1+r*x)^3 := one_le_pow₀ (by linarith)
      have hM : (z/x)*(r*x)≤Real.exp 1*mass x z r := by
        dsimp only [mass]
        calc
          _≤(z/x)*(r*x)*((1+r*x)^3*(Real.exp 1*Real.exp (-(r*x)/4))) := by
            apply le_mul_of_one_le_right (by positivity)
            simpa using mul_le_mul hp hE (by norm_num : (0:ℝ)≤1) (by positivity)
          _ = _ := by ring
      change |F p q a x z r-(z/x)^a*(if p=false ∧ q=true then -1 else 0)|≤_ at he
      dsimp only [C]
      nlinarith only [he,mul_le_mul_of_nonneg_left hM hR.le,hm,mul_nonneg hA.le hm]
    · rw [center,if_neg hux,sub_zero]
      have he := (Input3EulerBounds.value p q a ha x z r hz hzx hx4 hr.le).1
      have hU : 1≤r*x := le_of_not_ge hux
      have hp : (1+r*x)^2≤(r*x)*(1+r*x)^3 := by
        calc
          _≤(1+r*x)^3 := by rw [pow_succ]; apply le_mul_of_one_le_right (sq_nonneg _) (by linarith)
          _≤_ := le_mul_of_one_le_left (by positivity) hU
      have hM : P x z r ≤ mass x z r := by
        dsimp only [mass,P]
        nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0≤(z/x)*Real.exp (-(r*x)/4))]
      dsimp only [C]
      nlinarith only [he,hM,mul_nonneg (mul_nonneg hR.le (Real.exp_pos 1).le) hm,mul_nonneg hA.le hm]
  · have hk0 : 1≤k := by omega
    have hs := Input3EulerDerivatives.smooth p q a ha hx hz hr.le
    have he := H p q a ha x z r hz hzx hx4 hr k hk0 hk
    have hconst : iteratedDeriv k (fun t => F p q a x z t-center p q a x z r) r =
        iteratedDeriv k (F p q a x z) r := by
      rw [show (fun t => F p q a x z t-center p q a x z r) = (fun t => -center p q a x z r+F p q a x z t) by funext t; ring]
      exact iteratedDeriv_const_add (by omega) _
    rw [hconst]
    have hC : A≤C := by dsimp [C]; linarith [mul_pos hR (Real.exp_pos 1)]
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hm) (by positivity))

end Input3RadialCenter
