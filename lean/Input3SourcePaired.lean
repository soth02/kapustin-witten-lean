import Input3SourceTop
import Input3SourceProduct

open GmOffDiagSym159 Input3SeparatedKernel
open MWLitSpModeContract784 (ModeState cast24 Kmat Amode Hmode M3Tmode PiPlusMode)
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

/-- Coefficient with the convention cos·w₀ + sin·w₁ = Re(exp(iθ)·encode(w)). -/
noncomputable def encode (w : ModeState) (k : Fin 24) : ℂ :=
  (w 0 k : ℂ) - Complex.I * (w 1 k : ℂ)

theorem real_action (B : Matrix (Fin 24) (Fin 24) ℝ) (w : ModeState) (k : Fin 24) :
    ((Complex.ofRealHom.mapMatrix B).mulVec (encode w) k) =
      (B.mulVec (w 0) k : ℂ) - Complex.I * (B.mulVec (w 1) k : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, encode,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  change (B k l : ℂ) * _ = _
  ring

theorem H_of_pair (n : Lattice) :
    Hn n = -Complex.I • Complex.ofRealHom.mapMatrix (Kmat n) := by
  ext k l
  simp only [Hn, Kmat, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, RingHom.mapMatrix_apply, map_add, map_mul, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul]
  rfl

theorem encode_generator (n : Lattice) (s : ℝ) (w : ModeState) :
    (generator n s).mulVec (encode w) = encode ((s⁻¹ • Amode + Hmode n) w) := by
  funext k
  rw [generator, H_of_pair, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    show Ac = Complex.ofRealHom.mapMatrix (cast24 KWXprimeU0.Acoord) from rfl,
    real_action, real_action]
  change _ = (((s⁻¹ * ((cast24 KWXprimeU0.Acoord).mulVec (w 0) k) +
      -((Kmat n).mulVec (w 1) k) : ℝ) : ℂ)) - Complex.I *
    (((s⁻¹ * ((cast24 KWXprimeU0.Acoord).mulVec (w 1) k) +
      ((Kmat n).mulVec (w 0) k) : ℝ) : ℂ))
  push_cast
  simp only [smul_eq_mul]
  linear_combination ((Kmat n).mulVec (w 1) k : ℂ) * Complex.I_mul_I

theorem encode_normal (w : ModeState) :
    (cR (KWXprimeU0.M 3).transpose).mulVec (encode w) = encode (M3Tmode w) := by
  funext k
  exact real_action _ _ _

theorem encode_top (n : Lattice) (hn : n ≠ 0) (w : ModeState) :
    (cR KWXprimeU0.PiCoord).mulVec (encode w) = encode (PiPlusMode n w) := by
  funext k
  rw [show cR KWXprimeU0.PiCoord = Complex.ofRealHom.mapMatrix (cast24 KWXprimeU0.PiCoord)
    from rfl, real_action]
  simp only [PiPlusMode, hn, if_false]
  rfl

theorem kills_paired_top (n : Lattice) (hn : n ≠ 0) (y : ℝ) (u : ModeState)
    (hu : PiPlusMode n u = 0) : (kMinus n y 4).mulVec (encode u) = 0 := by
  apply kMinus_top_kills
  rw [encode_top n hn, hu]
  ext k
  simp [encode]

end Input3SourceHeight
