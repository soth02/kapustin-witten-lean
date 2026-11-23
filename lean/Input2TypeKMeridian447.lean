import Input2SeparatedTest433
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2TypeKMeridian447

/-- Derivative of the normalized horizontal coordinates `(y0/rho, y1/rho)` at a meridian
point `x` (`x 0 > 0`, `x 1 = 0`): it is `v ↦ (0, v 1 / x 0)`. -/
theorem meridian_normalized_hasFDerivAt (x : Euc3) (hx0 : 0 < x 0) (hx1 : x 1 = 0) :
    ∃ L : Euc3 →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun y : Euc3 => (y 0 * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹,
        y 1 * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹)) L x ∧
      ∀ v : Euc3, L v = (0, (x 0)⁻¹ * v 1) := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Euc3 => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hrho : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = x 0 := by
    rw [hx1, zero_pow two_ne_zero, add_zero]; exact Real.sqrt_sq hx0.le
  have hqne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    rw [hx1]; positivity
  have hrne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by
    rw [hrho]; exact hx0'
  have hq := ((hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x (hp 0)).add
    ((hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (hp 1))
  have hinv := (hasDerivAt_inv hrne).comp_hasFDerivAt x (hq.sqrt hqne)
  refine ⟨_, ((hp 0).mul hinv).prodMk ((hp 1).mul hinv), fun v => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    PiLp.proj_apply]
  rw [hrho, hx1]
  refine Prod.ext ?_ ?_
  · simp only [Nat.cast_ofNat]
    field_simp
    try ring
  · simp only [Nat.cast_ofNat, zero_mul, zero_add]

/-- Sign-generic core: the type-k field with scalar `(c + σ s)^k`. -/
theorem typek_meridian_fderiv_core (W : ℝ → ℝ → CValue → CValue) (k : ℕ) (φ ψ : CValue)
    (σ : ℂ)
    (hWd : DifferentiableAt ℝ (fun p : ℝ × ℝ => W p.1 p.2 φ) (1, 0))
    (hW10 : W 1 0 φ = φ)
    (hWs : HasDerivAt (fun s : ℝ => W 1 s φ) ψ 0)
    (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          σ * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        W (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (x : Euc3) (hx0 : 0 < x 0) (hx1 : x 1 = 0) :
    G x = φ ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) (1 : ℝ))) =
      (((x 0)⁻¹ : ℝ) : ℂ) • (ψ + ((k : ℂ) * σ) • φ) := by
  obtain ⟨L, hL, hLv⟩ := meridian_normalized_hasFDerivAt x hx0 hx1
  have hrho : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = x 0 := by
    rw [hx1, zero_pow two_ne_zero, add_zero]; exact Real.sqrt_sq hx0.le
  have hc1 : x 0 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹ = 1 := by
    rw [hrho]; exact mul_inv_cancel₀ hx0.ne'
  have hs0 : x 1 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹ = 0 := by
    rw [hx1, zero_mul]
  -- (1) value
  have hval : G x = φ := by
    rw [hG x, div_eq_mul_inv, div_eq_mul_inv, hc1, hs0]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, one_pow,
      one_smul, hW10]
  -- (3) the fibre-side map on ℝ × ℝ and its derivative along (0, 1)
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) (1, 0) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) (1, 0) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).differentiableAt
  have hscal : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => (((p.1 : ℝ) : ℂ) + σ * ((p.2 : ℝ) : ℂ)) ^ k) (1, 0) :=
    (h1.add (h2.const_mul σ)).pow k
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ × ℝ →L[ℝ] CValue, HasFDerivAt
      (fun p : ℝ × ℝ => ((((p.1 : ℝ) : ℂ) + σ * ((p.2 : ℝ) : ℂ)) ^ k) • W p.1 p.2 φ)
      F' (1, 0) := ⟨_, (hscal.smul hWd).hasFDerivAt⟩
  have hsl := ((((hasDerivAt_id' (x := (((0 : ℝ) : ℂ)))).const_mul σ).const_add
    (((1 : ℝ) : ℂ))).pow k).comp_ofReal
  have hline := hsl.smul hWs
  have hl : HasDerivAt (fun t : ℝ => ((1 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).prodMk (hasDerivAt_id' (x := (0 : ℝ)))
  have hFl := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => ((1 : ℝ), t))
    hF' hl
  have hF01 : F' ((0 : ℝ), (1 : ℝ)) = ψ + ((k : ℂ) * σ) • φ := by
    rw [hFl.unique hline]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, one_pow,
      one_smul, mul_one, hW10]
  -- (4) chain rule
  have hGeq : G = (fun p : ℝ × ℝ => ((((p.1 : ℝ) : ℂ) + σ * ((p.2 : ℝ) : ℂ)) ^ k) • W p.1 p.2 φ) ∘
      (fun y : Euc3 => (y 0 * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹,
        y 1 * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹)) := by
    funext y
    rw [hG y]
    simp only [Function.comp_apply, div_eq_mul_inv]
  have hF'x : HasFDerivAt
      (fun p : ℝ × ℝ => ((((p.1 : ℝ) : ℂ) + σ * ((p.2 : ℝ) : ℂ)) ^ k) • W p.1 p.2 φ) F'
      (x 0 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹, x 1 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹) := by
    rw [hc1, hs0]; exact hF'
  have hGd : HasFDerivAt G (F'.comp L) x := by
    rw [hGeq]; exact hF'x.comp x hL
  have hfd : fderiv ℝ G x = F'.comp L := hGd.fderiv
  have e1v : ∀ j : Fin 3,
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j (1 : ℝ)) : Euc3) 1 =
        (Pi.single j (1 : ℝ) : Fin 3 → ℝ) (1 : Fin 3) := fun j => rfl
  have h00 : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [hfd, ContinuousLinearMap.comp_apply, hLv, e1v,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide), mul_zero, h00, map_zero]
  · rw [hfd, ContinuousLinearMap.comp_apply, hLv, e1v,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide), mul_zero, h00, map_zero]
  · rw [hfd, ContinuousLinearMap.comp_apply, hLv, e1v, Pi.single_eq_same, mul_one]
    have hsm : ((0 : ℝ), (x 0)⁻¹) = (x 0)⁻¹ • ((0 : ℝ), (1 : ℝ)) := by
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rw [hsm]
    first
      | rw [map_smul]
      | rw [ContinuousLinearMap.map_smul]
    rw [hF01]
    first
      | exact (Complex.coe_smul _ _).symm
      | rw [Complex.coe_smul]
      | simp only [Complex.coe_smul]

theorem typek_meridian_fderiv (W : ℝ → ℝ → CValue → CValue) (k : ℕ) (φ ψ : CValue)
    (hWd : DifferentiableAt ℝ (fun p : ℝ × ℝ => W p.1 p.2 φ) (1, 0))
    (hW10 : W 1 0 φ = φ)
    (hWs : HasDerivAt (fun s : ℝ => W 1 s φ) ψ 0)
    (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        W (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (x : Euc3) (hx0 : 0 < x 0) (hx1 : x 1 = 0) :
    G x = φ ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) (1 : ℝ))) =
      (((x 0)⁻¹ : ℝ) : ℂ) • (ψ - ((k : ℂ) * Complex.I) • φ) := by
  have hG' : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          (-Complex.I) * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        W (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ := by
    intro y; rw [hG y, neg_mul, ← sub_eq_add_neg]
  obtain ⟨h1, h2, h3, h4⟩ :=
    typek_meridian_fderiv_core W k φ ψ (-Complex.I) hWd hW10 hWs G hG' x hx0 hx1
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, mul_neg, neg_smul, ← sub_eq_add_neg]

theorem typek_meridian_fderiv_plus (W : ℝ → ℝ → CValue → CValue) (k : ℕ) (φ ψ : CValue)
    (hWd : DifferentiableAt ℝ (fun p : ℝ × ℝ => W p.1 p.2 φ) (1, 0))
    (hW10 : W 1 0 φ = φ)
    (hWs : HasDerivAt (fun s : ℝ => W 1 s φ) ψ 0)
    (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        W (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (x : Euc3) (hx0 : 0 < x 0) (hx1 : x 1 = 0) :
    G x = φ ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) (1 : ℝ))) =
      (((x 0)⁻¹ : ℝ) : ℂ) • (ψ + ((k : ℂ) * Complex.I) • φ) :=
  typek_meridian_fderiv_core W k φ ψ Complex.I hWd hW10 hWs G hG x hx0 hx1

end Input2TypeKMeridian447
