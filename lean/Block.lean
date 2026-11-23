import Input2FormCertificate555
import Input2B2Identity575
import Input2B2Calculus575
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
open ComplexConjugate
open scoped InnerProductSpace ContDiff
namespace Input2B2Shifted581
abbrev E := EuclideanSpace ℂ (Fin 2)
noncomputable def entry (i j : Fin 2) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun n => if n = i then x j else 0)
    map_add' := by intros; ext n; simp; split <;> simp_all
    map_smul' := by intros; ext n; simp }
@[simp] theorem entry_apply (i j n : Fin 2) (x : E) :
    entry i j x n = if n = i then x j else 0 := rfl
noncomputable def mat (a b c d : ℝ) : E →L[ℝ] E :=
  a • entry 0 0 + b • entry 0 1 + c • entry 1 0 + d • entry 1 1
@[simp] theorem mat0 (a b c d : ℝ) (x : E) :
    mat a b c d x 0 = (a : ℂ) * x 0 + (b : ℂ) * x 1 := by
  simp [mat, Complex.real_smul]
@[simp] theorem mat1 (a b c d : ℝ) (x : E) :
    mat a b c d x 1 = (c : ℂ) * x 0 + (d : ℂ) * x 1 := by
  simp [mat, Complex.real_smul]
theorem mat_cont {a b c d : ℝ → ℝ} {s : Set ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) (hd : ContinuousOn d s) :
    ContinuousOn (fun t => mat (a t) (b t) (c t) (d t)) s :=
  ((ha.smul continuousOn_const |>.add (hb.smul continuousOn_const)).add
    (hc.smul continuousOn_const)).add (hd.smul continuousOn_const)
set_option maxHeartbeats 800000 in
theorem mat_deriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun t => mat (a t) (b t) (c t) (d t)) (mat a' b' c' d') t :=
  ((ha.smul_const (entry 0 0) |>.add (hb.smul_const (entry 0 1))).add
    (hc.smul_const (entry 1 0))).add (hd.smul_const (entry 1 1))
theorem mat_symm (a b d : ℝ) (x y : E) :
    (⟪mat a b b d x, y⟫_ℂ).re = (⟪x, mat a b b d y⟫_ℂ).re := by
  simp only [Input2B2Identity575.euc2_inner, mat0, mat1]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im]
  ring
theorem mat_diag (a d : ℝ) (x : E) :
    (⟪x, mat a 0 0 d x⟫_ℂ).re = a * Complex.normSq (x 0) + d * Complex.normSq (x 1) := by
  simp only [Input2B2Identity575.euc2_inner, mat0, mat1]
  simp only [Complex.normSq_apply, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring
theorem mat_identity (a w z r q11 q12 q22 q11' q12' q22' : ℝ)
    (h11 : q11 = r*w) (h12 : q12 = a*r) (h22 : q22 = -(r*z))
    (h12' : q12' = a*(w-z)) (x y : E) :
    ‖mat 0 (-r) r 0 y + mat (-a) z w a x‖^2 =
    ‖r • y‖^2 + (⟪x, mat (a^2+w^2-q11') 0 0 (a^2+z^2-q22') x⟫_ℂ).re +
    2*(⟪y, mat q11 q12 q12 q22 x⟫_ℂ).re +
    (⟪x, mat q11' q12' q12' q22' x⟫_ℂ).re := by
  rw [Input2B2Identity575.euc2_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Input2B2Identity575.euc2_norm_sq, mat_diag]
  simp only [PiLp.add_apply, mat0, mat1, Complex.ofReal_zero, Complex.ofReal_neg,
    zero_mul, add_zero, zero_add, neg_mul, Input2B2Identity575.euc2_inner]
  convert Input2B2Identity575.b2_pointwise_identity a w z r q11 q12 q22 q11' q12' q22'
    h11 h12 h22 h12' (x 0) (x 1) (y 0) (y 1) using 1 <;> ring
end Input2B2Shifted581
