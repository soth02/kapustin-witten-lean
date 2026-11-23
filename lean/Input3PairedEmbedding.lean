import Input3SourceSlab
import Input3PhysicalIdentification
import Input3SourceFiniteRows

open KWTargetPerturbation KWXprimeU1 Input3PhysicalKernel Input3SourceHeight Input3SourceModes
open GmOffDiagSym159 Input3SeparatedKernel CubeOrthogonality1160
open MWLitSpModeContract784 (ModeState embedModeProfile)
open MWLitSpModeOdeIffLphysSlabLean805 (flat_fderiv_embed)
set_option autoImplicit false
noncomputable section
namespace Input3PairedImage

theorem phase_trig (n : Lattice) (x : Tangent) (y : ℝ) :
    phase 3 n x = ((Real.cos (MWLitSpModeContract784.phase n (pt x y)) : ℝ) : ℂ) +
      ((Real.sin (MWLitSpModeContract784.phase n (pt x y)) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  unfold phase
  congr 1
  simp only [MWLitSpModeContract784.phase, MWLitSpModeContract784.xi, pt, Fin.snoc_castSucc,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [mul_comm Complex.I]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem embed_coord (n : Lattice) (w : ℝ → ModeState) (x : Tangent) (y : ℝ) (k : Fin 24) :
    coord k (embedModeProfile n w (pt x y)) = ((phase 3 n x * encode (w y) k).re : ℂ) := by
  rw [phase_trig n x y,coord_apply]
  simp only [Input3ModeJump.complexFlat, embedModeProfile, LinearEquiv.apply_symm_apply,
    pt_height, Pi.add_apply, Pi.smul_apply, smul_eq_mul, encode, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  push_cast
  ring

private theorem coord_slot (U : KWTargetPerturbation.Point → KWFmu370.St)
    (x : Tangent) (y : ℝ) (k : Fin 24) (j : Fin 4) :
    coord k (RhoD U j (pt x y)) =
      ((y * KWXprimeU0.flat (fderiv ℝ U (pt x y) (Pi.single j 1)) k : ℝ) : ℂ) := by
  rw [coord_apply]
  simp [RhoD,Input3ModeJump.complexFlat,pt_height]

theorem embed_tangent (n : Lattice) (w : ℝ → ModeState) (x : Tangent) (y : ℝ)
    (hw : DifferentiableAt ℝ w y) (j : Fin 3) (k : Fin 24) :
    coord k (RhoD (embedModeProfile n w) j.castSucc (pt x y)) =
      ((phase 3 n x * ((Complex.I * ((y*xi n j : ℝ) : ℂ)) * encode (w y) k)).re : ℂ) := by
  have hwp : DifferentiableAt ℝ w ((pt x y) 3) := (pt_height _ _) ▸ hw
  rw [phase_trig n x y,coord_slot,flat_fderiv_embed n w _ hwp]
  have hsum : (∑ m : Fin 3, MWLitSpModeContract784.xi n m *
      (Pi.single j.castSucc (1:ℝ) : KWTargetPerturbation.Point) m.castSucc) =
      MWLitSpModeContract784.xi n j := by
    simp [Pi.single_apply, mul_ite]
  rw [hsum,Pi.single_eq_of_ne (show (3 : Fin 4) ≠ j.castSucc from Ne.symm (Fin.castSucc_ne_last j)),pt_height]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,encode,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  change _ = (((_ : ℝ)) : ℂ)
  congr 1
  unfold xi MWLitSpModeContract784.xi
  ring

theorem embed_normal (n : Lattice) (w : ℝ → ModeState) (x : Tangent) (y : ℝ)
    (hw : DifferentiableAt ℝ w y) (k : Fin 24) :
    coord k (RhoD (embedModeProfile n w) 3 (pt x y)) =
      ((phase 3 n x * ((y:ℂ) * deriv (fun t => encode (w t) k) y)).re : ℂ) := by
  have hwp : DifferentiableAt ℝ w ((pt x y) 3) := (pt_height _ _) ▸ hw
  rw [phase_trig n x y,coord_slot,flat_fderiv_embed n w _ hwp,(encode_deriv hw k).deriv]
  have hsum : (∑ m : Fin 3, MWLitSpModeContract784.xi n m *
      (Pi.single (3:Fin 4) (1:ℝ) : KWTargetPerturbation.Point) m.castSucc) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    rw [Pi.single_eq_of_ne (show m.castSucc ≠ (3 : Fin 4) from Fin.castSucc_ne_last m),mul_zero]
  rw [hsum,Pi.single_eq_same,pt_height]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,encode,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  congr 1
  ring

end Input3PairedImage
