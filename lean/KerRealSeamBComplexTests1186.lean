import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.LinearCombination

/-!
# J10 seam (b) unit U3 (1186): real tests on `ℝ²` to complex tests on `ℂ`

`seamB_complexTests1186` is `KerRealSeamBPort1183.U3_stmt` (contract src :155-162), proved on pinned Mathlib only.
The six premise-free definitions are restated verbatim from `src/KerRealSeamBPortContract1183.lean:48-78`
(this module does NOT import the contract; the statement match lives in the check unit).

Route (accepted Written 1174 PROOF §3, contract CONTRACT.md:78): `toR2` is literally `Complex.measurableEquivPi`
(volume preserving), and the ℝ-linear equivalence `eL` under it computes the derivatives in the directions `1`, `I`
as `dX`, `dW`. A complex test `φ` splits as `rePart φ ∘ toR2 + I • imPart φ ∘ toR2`; on each real part the two
real weak equations recombine C-linearly: `∫ (Q - iP)(ψ_x + iψ_w)/2 = ½(-∫aψ - i∫bψ) = -∫ ((a+ib)/2) ψ`.
-/

set_option autoImplicit false

namespace KerRealSeamBComplexTests1186

open MeasureTheory

/-! ## Verbatim restatement of the contract definitions (src/KerRealSeamBPortContract1183.lean:48-78) -/

noncomputable def dX (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ := fderiv ℝ φ q (Pi.single 0 1)
noncomputable def dW (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ := fderiv ℝ φ q (Pi.single 1 1)
noncomputable def toR2 (w : ℂ) : Fin 2 → ℝ := ![w.re, w.im]
noncomputable def cplxU (P Q : (Fin 2 → ℝ) → ℝ) (w : ℂ) : ℂ := (Q (toR2 w) : ℂ) - Complex.I * (P (toR2 w) : ℂ)
noncomputable def cplxG (a b : (Fin 2 → ℝ) → ℝ) (w : ℂ) : ℂ := ((a (toR2 w) : ℂ) + Complex.I * (b (toR2 w) : ℂ)) / 2
def WeakAt (P Q a b φ : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∫ q, (P q * dW φ q + Q q * dX φ q)) = -∫ q, a q * φ q ∧ (∫ q, (Q q * dW φ q - P q * dX φ q)) = -∫ q, b q * φ q

/-! ## The identification `ℂ = ℝ²` -/

/-- The ℝ-linear equivalence underlying `Complex.measurableEquivPi`. -/
noncomputable def eL : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun.toContinuousLinearEquiv

/-- `toR2` is literally the volume-preserving `Complex.measurableEquivPi` (axis order re, im). -/
theorem toR2_eq_measurableEquivPi : (toR2 : ℂ → Fin 2 → ℝ) = ⇑Complex.measurableEquivPi := rfl

theorem toR2_eq_eL : (toR2 : ℂ → Fin 2 → ℝ) = ⇑eL := rfl

theorem toR2_one : toR2 1 = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [toR2]

theorem toR2_I : toR2 Complex.I = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [toR2]

/-- Change of variables along `toR2` (no integrability needed). -/
theorem integral_comp_toR2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (Fin 2 → ℝ) → E) :
    ∫ w : ℂ, F (toR2 w) = ∫ q, F q :=
  Complex.volume_preserving_equiv_pi.integral_comp' F

/-- First discriminator (b), general direction. -/
theorem fderiv_comp_toR2_apply (ψ : (Fin 2 → ℝ) → ℝ) (w v : ℂ) :
    fderiv ℝ (fun z => ψ (toR2 z)) w v = fderiv ℝ ψ (toR2 w) (toR2 v) := by
  have h := eL.comp_right_fderiv (f := ψ) (x := w)
  have e : (fun z => ψ (toR2 z)) = ψ ∘ ⇑eL := rfl
  rw [e, h]
  rfl

/-- First discriminator (b): direction `1` is `dX`. -/
theorem fderiv_comp_toR2_one (ψ : (Fin 2 → ℝ) → ℝ) (w : ℂ) :
    fderiv ℝ (fun z => ψ (toR2 z)) w 1 = dX ψ (toR2 w) := by
  rw [fderiv_comp_toR2_apply, toR2_one]; rfl

/-- First discriminator (b): direction `I` is `dW`. -/
theorem fderiv_comp_toR2_I (ψ : (Fin 2 → ℝ) → ℝ) (w : ℂ) :
    fderiv ℝ (fun z => ψ (toR2 z)) w Complex.I = dW ψ (toR2 w) := by
  rw [fderiv_comp_toR2_apply, toR2_I]; rfl

/-! ## Real and imaginary parts of a complex test, transported to `ℝ²` -/

noncomputable def rePart (φ : ℂ → ℂ) (q : Fin 2 → ℝ) : ℝ := (φ (eL.symm q)).re
noncomputable def imPart (φ : ℂ → ℂ) (q : Fin 2 → ℝ) : ℝ := (φ (eL.symm q)).im

theorem rePart_toR2 (φ : ℂ → ℂ) (z : ℂ) : rePart φ (toR2 z) = (φ z).re := by
  show (φ (eL.symm (eL z))).re = (φ z).re
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem imPart_toR2 (φ : ℂ → ℂ) (z : ℂ) : imPart φ (toR2 z) = (φ z).im := by
  show (φ (eL.symm (eL z))).im = (φ z).im
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem value_split (φ : ℂ → ℂ) (w : ℂ) :
    φ w = ((rePart φ (toR2 w) : ℝ) : ℂ) + Complex.I * ((imPart φ (toR2 w) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [rePart_toR2, imPart_toR2]

theorem fderiv_re_apply {φ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ φ w) (v : ℂ) :
    fderiv ℝ (fun z => (φ z).re) w v = (fderiv ℝ φ w v).re := by
  have hc := (Complex.reCLM.hasFDerivAt (x := φ w)).comp w h.hasFDerivAt
  have he : (fun z => (φ z).re) = ⇑Complex.reCLM ∘ φ := by funext z; simp
  rw [he, hc.fderiv]; simp

theorem fderiv_im_apply {φ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ φ w) (v : ℂ) :
    fderiv ℝ (fun z => (φ z).im) w v = (fderiv ℝ φ w v).im := by
  have hc := (Complex.imCLM.hasFDerivAt (x := φ w)).comp w h.hasFDerivAt
  have he : (fun z => (φ z).im) = ⇑Complex.imCLM ∘ φ := by funext z; simp
  rw [he, hc.fderiv]; simp

theorem fderiv_split {φ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ φ w) (v : ℂ) :
    fderiv ℝ φ w v = ((fderiv ℝ (rePart φ) (toR2 w) (toR2 v) : ℝ) : ℂ) +
      Complex.I * ((fderiv ℝ (imPart φ) (toR2 w) (toR2 v) : ℝ) : ℂ) := by
  have er : (fun z => (φ z).re) = fun z => rePart φ (toR2 z) := by funext z; rw [rePart_toR2]
  have ei : (fun z => (φ z).im) = fun z => imPart φ (toR2 z) := by funext z; rw [imPart_toR2]
  have h1 : (fderiv ℝ φ w v).re = fderiv ℝ (rePart φ) (toR2 w) (toR2 v) := by
    rw [← fderiv_re_apply h, er, fderiv_comp_toR2_apply]
  have h2 : (fderiv ℝ φ w v).im = fderiv ℝ (imPart φ) (toR2 w) (toR2 v) := by
    rw [← fderiv_im_apply h, ei, fderiv_comp_toR2_apply]
  apply Complex.ext <;> simp [h1, h2]

theorem contDiff_rePart {φ : ℂ → ℂ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (rePart φ) :=
  Complex.reCLM.contDiff.comp (hφ.comp eL.symm.contDiff)

theorem contDiff_imPart {φ : ℂ → ℂ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (imPart φ) :=
  Complex.imCLM.contDiff.comp (hφ.comp eL.symm.contDiff)

theorem hasCompactSupport_rePart {φ : ℂ → ℂ} (hs : HasCompactSupport φ) : HasCompactSupport (rePart φ) :=
  (hs.comp_homeomorph eL.symm.toHomeomorph).comp_left (g := Complex.re) Complex.zero_re

theorem hasCompactSupport_imPart {φ : ℂ → ℂ} (hs : HasCompactSupport φ) : HasCompactSupport (imPart φ) :=
  (hs.comp_homeomorph eL.symm.toHomeomorph).comp_left (g := Complex.im) Complex.zero_im

/-! ## The real-test recombination on `ℝ²` -/

/-- Integrand of the complex-test identity at a real test `ψ`, on `ℝ²`. -/
noncomputable def Lfun (P Q ψ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℂ :=
  ((Q q : ℂ) - Complex.I * (P q : ℂ)) * (((dX ψ q : ℂ) + Complex.I * (dW ψ q : ℂ)) / 2)

/-- Right side integrand at a real test `ψ`, on `ℝ²`. -/
noncomputable def Rfun (a b ψ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℂ :=
  (((a q : ℂ) + Complex.I * (b q : ℂ)) / 2) * (ψ q : ℂ)

theorem Lfun_eq (P Q ψ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    Lfun P Q ψ q = (1 / 2 : ℂ) * (((P q * dW ψ q + Q q * dX ψ q : ℝ) : ℂ) +
      Complex.I * ((Q q * dW ψ q - P q * dX ψ q : ℝ) : ℂ)) := by
  unfold Lfun
  push_cast
  linear_combination (-((P q : ℂ) * (dW ψ q : ℂ)) / 2) * Complex.I_sq

theorem Rfun_eq (a b ψ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    Rfun a b ψ q = (1 / 2 : ℂ) * (((a q * ψ q : ℝ) : ℂ) + Complex.I * ((b q * ψ q : ℝ) : ℂ)) := by
  unfold Rfun
  push_cast
  ring

theorem integral_half_combo (A B : (Fin 2 → ℝ) → ℝ) (hA : Integrable A) (hB : Integrable B) :
    ∫ q, (1 / 2 : ℂ) * (((A q : ℝ) : ℂ) + Complex.I * ((B q : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (((∫ q, A q : ℝ) : ℂ) + Complex.I * ((∫ q, B q : ℝ) : ℂ)) := by
  rw [integral_const_mul, integral_add hA.ofReal (hB.ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]

theorem one_le_top' : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) := by exact_mod_cast le_top

theorem continuous_dX {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) : Continuous (dX ψ) :=
  (hψ.continuous_fderiv one_le_top').clm_apply continuous_const

theorem continuous_dW {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) : Continuous (dW ψ) :=
  (hψ.continuous_fderiv one_le_top').clm_apply continuous_const

theorem integrable_parts (P Q a b ψ : (Fin 2 → ℝ) → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (ha : Continuous a) (hb : Continuous b) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun q => P q * dW ψ q + Q q * dX ψ q) ∧ Integrable (fun q => Q q * dW ψ q - P q * dX ψ q) ∧
      Integrable (fun q => a q * ψ q) ∧ Integrable (fun q => b q * ψ q) := by
  have hX := continuous_dX hψ
  have hW := continuous_dW hψ
  have sX : HasCompactSupport (dX ψ) := hs.fderiv_apply (𝕜 := ℝ) _
  have sW : HasCompactSupport (dW ψ) := hs.fderiv_apply (𝕜 := ℝ) _
  have i1 : Integrable (fun q => P q * dW ψ q) :=
    (hP.mul hW).integrable_of_hasCompactSupport (sW.mul_left (f := P))
  have i2 : Integrable (fun q => Q q * dX ψ q) :=
    (hQ.mul hX).integrable_of_hasCompactSupport (sX.mul_left (f := Q))
  have i3 : Integrable (fun q => Q q * dW ψ q) :=
    (hQ.mul hW).integrable_of_hasCompactSupport (sW.mul_left (f := Q))
  have i4 : Integrable (fun q => P q * dX ψ q) :=
    (hP.mul hX).integrable_of_hasCompactSupport (sX.mul_left (f := P))
  have i5 : Integrable (fun q => a q * ψ q) :=
    (ha.mul hψ.continuous).integrable_of_hasCompactSupport (hs.mul_left (f := a))
  have i6 : Integrable (fun q => b q * ψ q) :=
    (hb.mul hψ.continuous).integrable_of_hasCompactSupport (hs.mul_left (f := b))
  exact ⟨i1.add i2, i3.sub i4, i5, i6⟩

theorem integrable_Lfun (P Q a b ψ : (Fin 2 → ℝ) → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (ha : Continuous a) (hb : Continuous b) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hs : HasCompactSupport ψ) :
    Integrable (Lfun P Q ψ) := by
  obtain ⟨iA, iB, -, -⟩ := integrable_parts P Q a b ψ hP hQ ha hb hψ hs
  have e : Lfun P Q ψ = fun q => (1 / 2 : ℂ) * (((P q * dW ψ q + Q q * dX ψ q : ℝ) : ℂ) +
      Complex.I * ((Q q * dW ψ q - P q * dX ψ q : ℝ) : ℂ)) := funext (Lfun_eq P Q ψ)
  rw [e]
  exact ((iA.ofReal).add (iB.ofReal.const_mul Complex.I)).const_mul (1 / 2 : ℂ)

theorem integrable_Rfun (P Q a b ψ : (Fin 2 → ℝ) → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (ha : Continuous a) (hb : Continuous b) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hs : HasCompactSupport ψ) :
    Integrable (Rfun a b ψ) := by
  obtain ⟨-, -, ia, ib⟩ := integrable_parts P Q a b ψ hP hQ ha hb hψ hs
  have e : Rfun a b ψ = fun q => (1 / 2 : ℂ) * (((a q * ψ q : ℝ) : ℂ) +
      Complex.I * ((b q * ψ q : ℝ) : ℂ)) := funext (Rfun_eq a b ψ)
  rw [e]
  exact ((ia.ofReal).add (ib.ofReal.const_mul Complex.I)).const_mul (1 / 2 : ℂ)

/-- The real-test step: for one real test `ψ`, the two real weak equations (2.1) recombine into the
complex-test identity (on `ℝ²`). -/
theorem realTest_identity (P Q a b ψ : (Fin 2 → ℝ) → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (ha : Continuous a) (hb : Continuous b) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hs : HasCompactSupport ψ)
    (hW : WeakAt P Q a b ψ) :
    ∫ q, Lfun P Q ψ q = -∫ q, Rfun a b ψ q := by
  obtain ⟨iA, iB, ia, ib⟩ := integrable_parts P Q a b ψ hP hQ ha hb hψ hs
  calc ∫ q, Lfun P Q ψ q
      = ∫ q, (1 / 2 : ℂ) * (((P q * dW ψ q + Q q * dX ψ q : ℝ) : ℂ) +
          Complex.I * ((Q q * dW ψ q - P q * dX ψ q : ℝ) : ℂ)) := by
        congr 1; funext q; exact Lfun_eq P Q ψ q
    _ = (1 / 2 : ℂ) * (((∫ q, (P q * dW ψ q + Q q * dX ψ q) : ℝ) : ℂ) +
          Complex.I * ((∫ q, (Q q * dW ψ q - P q * dX ψ q) : ℝ) : ℂ)) := integral_half_combo _ _ iA iB
    _ = (1 / 2 : ℂ) * (((-∫ q, a q * ψ q : ℝ) : ℂ) + Complex.I * ((-∫ q, b q * ψ q : ℝ) : ℂ)) := by
        rw [hW.1, hW.2]
    _ = -((1 / 2 : ℂ) * (((∫ q, a q * ψ q : ℝ) : ℂ) + Complex.I * ((∫ q, b q * ψ q : ℝ) : ℂ))) := by
        push_cast; ring
    _ = -∫ q, (1 / 2 : ℂ) * (((a q * ψ q : ℝ) : ℂ) + Complex.I * ((b q * ψ q : ℝ) : ℂ)) := by
        rw [integral_half_combo _ _ ia ib]
    _ = -∫ q, Rfun a b ψ q := by
        congr 2; funext q; exact (Rfun_eq a b ψ q).symm

/-! ## U3 -/

/-- **U3** (`KerRealSeamBPort1183.U3_stmt`): (2.1) for all real tests gives continuity of `U` and the
complex-test hypothesis `hweak` of `dbar_weak_solution_contDiff1179`. -/
theorem seamB_complexTests1186 (P Q a b : (Fin 2 → ℝ) → ℝ) (hP : Continuous P) (hQ : Continuous Q) (ha : Continuous a)
    (hb : Continuous b)
    (hw : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → WeakAt P Q a b φ) :
    Continuous (cplxU P Q) ∧
    ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      ∫ w : ℂ, cplxU P Q w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = -∫ w : ℂ, cplxG a b w * φ w := by
  refine ⟨?_, ?_⟩
  · have ht : Continuous toR2 := eL.continuous
    exact (Complex.continuous_ofReal.comp (hQ.comp ht)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (hP.comp ht)))
  · intro φ hφ hφs
    have hd : Differentiable ℝ φ := hφ.differentiable one_le_top'
    have h1 := contDiff_rePart hφ
    have h2 := contDiff_imPart hφ
    have s1 := hasCompactSupport_rePart hφs
    have s2 := hasCompactSupport_imPart hφs
    have hL : ∫ w : ℂ, cplxU P Q w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) =
        ∫ q, (Lfun P Q (rePart φ) q + Complex.I * Lfun P Q (imPart φ) q) := by
      rw [← integral_comp_toR2 (fun q => Lfun P Q (rePart φ) q + Complex.I * Lfun P Q (imPart φ) q)]
      congr 1; funext w
      rw [fderiv_split (hd w) 1, fderiv_split (hd w) Complex.I, toR2_one, toR2_I]
      simp only [cplxU, Lfun, dX, dW]
      ring
    have hR : ∫ w : ℂ, cplxG a b w * φ w =
        ∫ q, (Rfun a b (rePart φ) q + Complex.I * Rfun a b (imPart φ) q) := by
      rw [← integral_comp_toR2 (fun q => Rfun a b (rePart φ) q + Complex.I * Rfun a b (imPart φ) q)]
      congr 1; funext w
      rw [value_split φ w]
      simp only [cplxG, Rfun]
      ring
    rw [hL, hR,
      integral_add (integrable_Lfun P Q a b _ hP hQ ha hb h1 s1)
        ((integrable_Lfun P Q a b _ hP hQ ha hb h2 s2).const_mul Complex.I),
      integral_add (integrable_Rfun P Q a b _ hP hQ ha hb h1 s1)
        ((integrable_Rfun P Q a b _ hP hQ ha hb h2 s2).const_mul Complex.I),
      integral_const_mul, integral_const_mul,
      realTest_identity P Q a b _ hP hQ ha hb h1 s1 (hw _ h1 s1),
      realTest_identity P Q a b _ hP hQ ha hb h2 s2 (hw _ h2 s2)]
    ring

end KerRealSeamBComplexTests1186
