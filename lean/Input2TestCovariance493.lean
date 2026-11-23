import Input2MeridianLiteral451
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators
namespace Input2TestCovariance493
noncomputable def D (c s : ℝ) (v : Vec) : Vec :=
  ![v 0, (c^2-s^2)*v 1-(2*s*c)*v 2, (2*s*c)*v 1+(c^2-s^2)*v 2]
noncomputable def Gr (c s : ℝ) (w : Fin 8 → Vec) : Fin 8 → Vec :=
  ![D c s (w 0), D c s (c • w 1-s • w 2), D c s (s • w 1+c • w 2),
    D c s (w 3), D c s (w 4), D c s (c • w 5-s • w 6),
    D c s (s • w 5+c • w 6), D c s (w 7)]
noncomputable def W (c s : ℝ) (z : CValue) : CValue :=
  KWPairPrincipal314.complexify (Gr c s (KWPairPrincipal314.reSlots z))
    (Gr c s (KWPairPrincipal314.imSlots z))
set_option maxHeartbeats 800000 in
theorem Gr_group (c s a b : ℝ) (w : Fin 8 → Vec) :
    Gr c s (Gr a b w) = Gr (c*a-s*b) (s*a+c*b) w := by
  funext r j
  fin_cases r <;> fin_cases j <;>
    simp [Gr, D, Pi.smul_apply, smul_eq_mul] <;> ring
set_option maxHeartbeats 800000 in
theorem W_smul (c s : ℝ) (t : ℂ) (z : CValue) :
    W c s (t • z) = t • W c s z := by
  apply PiLp.ext
  intro rj
  rcases rj with ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> apply Complex.ext <;>
    simp [W, Gr, D, KWPairPrincipal314.complexify, KWPairPrincipal314.reSlots,
      KWPairPrincipal314.imSlots, Complex.mul_re, Complex.mul_im] <;> ring
theorem W_group (c s a b : ℝ) (z : CValue) :
    W c s (W a b z) = W (c*a-s*b) (s*a+c*b) z := by
  simp only [W, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, Gr_group]
theorem W_real (c s t : ℝ) (z : CValue) :
    W c s (t • z) = t • W c s z := by
  simpa only [Complex.coe_smul] using W_smul c s (t : ℂ) z
theorem rotation_radius (s x t : ℝ) :
    (Real.cos s*x+Real.sin s*t)^2+(- (Real.sin s*x)+Real.cos s*t)^2 = x^2+t^2 := by
  calc
    _ = (Real.cos s^2+Real.sin s^2)*(x^2+t^2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
theorem cancel_pair (c s a b : ℝ) (h : c^2+s^2=1) :
    c*(c*a+s*b)-s*(-s*a+c*b)=a ∧
    s*(c*a+s*b)+c*(-s*a+c*b)=b := by
  constructor
  · calc
      _ = (c^2+s^2)*a := by ring
      _ = a := by rw [h]; ring
  · calc
      _ = (c^2+s^2)*b := by ring
      _ = b := by rw [h]; ring
theorem phase_minus (s a b : ℝ) :
    ((Real.cos s*a+Real.sin s*b : ℝ) : ℂ)-Complex.I*((-Real.sin s*a+Real.cos s*b : ℝ) : ℂ) =
      Complex.exp ((s : ℂ)*Complex.I)*((a : ℂ)-Complex.I*(b : ℂ)) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  <;> ring
theorem phase_plus (s a b : ℝ) :
    ((Real.cos s*a+Real.sin s*b : ℝ) : ℂ)+Complex.I*((-Real.sin s*a+Real.cos s*b : ℝ) : ℂ) =
      Complex.exp (-((s : ℂ)*Complex.I))*((a : ℂ)+Complex.I*(b : ℂ)) := by
  rw [neg_mul_eq_neg_mul, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  <;> ring
theorem test_covariance_minus (ξ τ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (s : ℝ) (y Ry : Euc3)
    (hR0 : Ry 0 = Real.cos s * y 0 + Real.sin s * y 1)
    (hR1 : Ry 1 = -(Real.sin s * y 0) + Real.cos s * y 1)
    (hR2 : Ry 2 = y 2) :
    Wcs (Real.cos s) (Real.sin s) ((τ (Ry 0 ^ 2 + Ry 1 ^ 2) * ξ (Ry 2)) • G Ry) =
      Complex.exp ((((k : ℝ) * s : ℝ) : ℂ) * Complex.I) •
        ((τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) := by
  have hDc : Dcs = D := by funext c t v; exact hDcs c t v
  have hGr : Grcs = Gr := by
    funext c t w
    simp only [hGrcs, hDc, Gr]
  have hWeq : Wcs = W := by
    funext c t z
    simp only [hWcs, hGr, W]
  rw [hWeq] at hG ⊢
  have hr : Ry 0 ^ 2 + Ry 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [hR0, hR1]
    exact rotation_radius s (y 0) (y 1)
  let r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  let a := y 0 / r
  let b := y 1 / r
  have ha : Ry 0 / Real.sqrt (Ry 0 ^ 2 + Ry 1 ^ 2) = Real.cos s*a+Real.sin s*b := by
    rw [hr, hR0]; dsimp [a,b,r]; ring
  have hb : Ry 1 / Real.sqrt (Ry 0 ^ 2 + Ry 1 ^ 2) = -Real.sin s*a+Real.cos s*b := by
    rw [hr, hR1]; dsimp [a,b,r]; ring
  have hc := cancel_pair (Real.cos s) (Real.sin s) a b (Real.cos_sq_add_sin_sq s)
  rw [hG Ry, hG y, ha, hb, hr, hR2, W_real, W_smul, W_group, hc.1, hc.2]
  rw [phase_minus, mul_pow, ← Complex.exp_nat_mul]
  have he : (k : ℂ) * ((s : ℂ)*Complex.I) = ((((k : ℝ)*s : ℝ) : ℂ)*Complex.I) := by push_cast; ring
  rw [he]
  simp only [← Complex.coe_smul, smul_smul]
  dsimp only [a,b,r]
  congr 1 <;> push_cast <;> ring


theorem test_covariance_plus (ξ τ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (s : ℝ) (y Ry : Euc3)
    (hR0 : Ry 0 = Real.cos s * y 0 + Real.sin s * y 1)
    (hR1 : Ry 1 = -(Real.sin s * y 0) + Real.cos s * y 1)
    (hR2 : Ry 2 = y 2) :
    Wcs (Real.cos s) (Real.sin s) ((τ (Ry 0 ^ 2 + Ry 1 ^ 2) * ξ (Ry 2)) • G Ry) =
      Complex.exp (-((((k : ℝ) * s : ℝ) : ℂ) * Complex.I)) •
        ((τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) := by
  have hDc : Dcs = D := by funext c t v; exact hDcs c t v
  have hGr : Grcs = Gr := by
    funext c t w
    simp only [hGrcs, hDc, Gr]
  have hWeq : Wcs = W := by
    funext c t z
    simp only [hWcs, hGr, W]
  rw [hWeq] at hG ⊢
  have hr : Ry 0 ^ 2 + Ry 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [hR0, hR1]
    exact rotation_radius s (y 0) (y 1)
  let r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  let a := y 0 / r
  let b := y 1 / r
  have ha : Ry 0 / Real.sqrt (Ry 0 ^ 2 + Ry 1 ^ 2) = Real.cos s*a+Real.sin s*b := by
    rw [hr, hR0]; dsimp [a,b,r]; ring
  have hb : Ry 1 / Real.sqrt (Ry 0 ^ 2 + Ry 1 ^ 2) = -Real.sin s*a+Real.cos s*b := by
    rw [hr, hR1]; dsimp [a,b,r]; ring
  have hc := cancel_pair (Real.cos s) (Real.sin s) a b (Real.cos_sq_add_sin_sq s)
  rw [hG Ry, hG y, ha, hb, hr, hR2, W_real, W_smul, W_group, hc.1, hc.2]
  rw [phase_plus, mul_pow, ← Complex.exp_nat_mul]
  have he : (k : ℂ) * (-((s : ℂ)*Complex.I)) = (-((((k : ℝ)*s : ℝ) : ℂ)*Complex.I)) := by push_cast; ring
  rw [he]
  simp only [← Complex.coe_smul, smul_smul]
  dsimp only [a,b,r]
  congr 1 <;> push_cast <;> ring



end Input2TestCovariance493
