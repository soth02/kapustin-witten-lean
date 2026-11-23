import KerRealJoinObjects796
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# J10 seam (b) unit U4b (1186): back-transfer of smoothness from `ℂ` to `ℝ²`

Target: `KerRealSeamBPort1183.U4b_stmt` (contract src :172-175), accepted Written 1174 PROOF §4.
The contract module is NOT imported (it holds sorry theorems and is not a supplier); its two premise-free
definitions `toR2` and `cplxU` (contract src :54, :58-59) are restated verbatim below and matched against the
contract only in the check unit `checks/KerRealSeamBBackTransfer1186Check.lean`.

Route: `ofR2 q = q 0 + i q 1` is a right inverse of `toR2`, so `cplxU P Q (ofR2 q) = Q q - i P q`;
hence `P = -Im ∘ (cplxU P Q ∘ ofR2)` and `Q = Re ∘ (cplxU P Q ∘ ofR2)`, compositions of `C^∞` maps with
continuous `ℝ`-linear ones; `pair x y = (WithLp.equiv 2 _).symm ![x, y]` is coordinatewise, so `contDiff_piLp`
reduces the pair map to `P` and `Q`.
-/

set_option autoImplicit false

namespace KerRealSeamBBackTransfer1186

/-- Verbatim `KerRealSeamBPort1183.toR2` (contract src :54): `ζ = x + i w ↦ ![x, w]`. -/
noncomputable def toR2 (w : ℂ) : Fin 2 → ℝ := ![w.re, w.im]

/-- Verbatim `KerRealSeamBPort1183.cplxU` (contract src :58-59): `U = Q − i P` on `ℂ`. -/
noncomputable def cplxU (P Q : (Fin 2 → ℝ) → ℝ) (w : ℂ) : ℂ :=
  (Q (toR2 w) : ℂ) - Complex.I * (P (toR2 w) : ℂ)

/-- The identification `ℝ² → ℂ`, `q ↦ q 0 + i q 1` (inverse of `toR2`). -/
noncomputable def ofR2 (q : Fin 2 → ℝ) : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I

theorem toR2_ofR2 (q : Fin 2 → ℝ) : toR2 (ofR2 q) = q := by
  funext i
  fin_cases i <;> simp [toR2, ofR2]

theorem contDiff_ofR2 : ContDiff ℝ (↑(⊤ : ℕ∞)) ofR2 := by
  have h0 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => ((q 0 : ℝ) : ℂ)) := by
    have h := Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 2) (n := (↑(⊤ : ℕ∞))))
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => ((q 1 : ℝ) : ℂ)) := by
    have h := Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2) (n := (↑(⊤ : ℕ∞))))
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
  exact h0.add (h1.mul contDiff_const)

/-- `Re (U ∘ ofR2) = Q` pointwise. -/
theorem cplxU_ofR2_re (P Q : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : (cplxU P Q (ofR2 q)).re = Q q := by
  simp [cplxU, toR2_ofR2]

/-- `Im (U ∘ ofR2) = -P` pointwise. -/
theorem cplxU_ofR2_im (P Q : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : (cplxU P Q (ofR2 q)).im = -P q := by
  simp [cplxU, toR2_ofR2]

/-- The pointwise identity `P q = −(cplxU P Q (ofR2 q)).im` (1174 PROOF §4, `R = −Im U`). -/
theorem P_eq_neg_im_cplxU (P Q : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : P q = -(cplxU P Q (ofR2 q)).im := by
  rw [cplxU_ofR2_im, neg_neg]

/-- The pointwise identity `Q q = (cplxU P Q (ofR2 q)).re` (1174 PROOF §4, `I = Re U`). -/
theorem Q_eq_re_cplxU (P Q : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : Q q = (cplxU P Q (ofR2 q)).re :=
  (cplxU_ofR2_re P Q q).symm

theorem contDiff_P_of_cplxU (P Q : (Fin 2 → ℝ) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (cplxU P Q)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) P := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q => -(Complex.imCLM (cplxU P Q (ofR2 q)))) :=
    (Complex.imCLM.contDiff.comp (hU.comp contDiff_ofR2)).neg
  have hfun : (fun q => -(Complex.imCLM (cplxU P Q (ofR2 q)))) = P := by
    funext q
    rw [Complex.imCLM_apply, ← P_eq_neg_im_cplxU]
  rwa [hfun] at h

theorem contDiff_Q_of_cplxU (P Q : (Fin 2 → ℝ) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (cplxU P Q)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) Q := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q => Complex.reCLM (cplxU P Q (ofR2 q))) :=
    Complex.reCLM.contDiff.comp (hU.comp contDiff_ofR2)
  have hfun : (fun q => Complex.reCLM (cplxU P Q (ofR2 q))) = Q := by
    funext q
    rw [Complex.reCLM_apply, ← Q_eq_re_cplxU]
  rwa [hfun] at h

/-- U4b: smoothness of `U = Q − iP` on `ℂ` gives smoothness of `q ↦ pair (P q) (Q q)` on `ℝ²`. -/
theorem seamB_backTransfer1186 (P Q : (Fin 2 → ℝ) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (cplxU P Q)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => KWJoinObjects796.pair (P q) (Q q)) := by
  have hP := contDiff_P_of_cplxU P Q hU
  have hQ := contDiff_Q_of_cplxU P Q hU
  refine (contDiff_piLp 2).2 (fun i => ?_)
  fin_cases i
  · show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q => P q)
    exact hP
  · show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q => Q q)
    exact hQ

end KerRealSeamBBackTransfer1186
