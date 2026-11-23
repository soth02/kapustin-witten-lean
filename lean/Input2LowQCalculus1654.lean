import Input2LowQScalDiag626
import Input2LowQScalOff626
import Input2LowQScalCont626
import Input2B4ShiftGen601
import Input2B4ShiftEntries601
import Mathlib.Data.Matrix.Notation
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
namespace Input2LowQCalculus1654

noncomputable def fQ (k s : ℝ) (i j : Fin 4) (b : ℝ) : ℝ :=
  let r := Real.sqrt (1 - b ^ 2)
  (!![(k-2)*b-r^2/(2*b), s*r^3/b, r*(k+1/2), -s*r^2;
      s*r^3/b, (k-1)*b+r^2/(2*b), -s*r^2, r*(k-1/2);
      r*(k+1/2), -s*r^2, -(k-1)*b+3*r^2/(2*b), -s*r^3/b;
      -s*r^2, r*(k-1/2), -s*r^3/b, -k*b+r^2/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ) i j

noncomputable def fQp (k s : ℝ) (i j : Fin 4) (b : ℝ) : ℝ :=
  let r := Real.sqrt (1 - b ^ 2)
  (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ) i j


theorem entries_deriv (k s b : Real) (hb : b ∈ Set.Ioo (0 : Real) 1) :
    forall i j, HasDerivAt (fQ k s i j) (fQp k s i j b) b := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Input2LowQScalDiag626.q00_deriv k b hb
  · exact Input2LowQScalOff626.q01_deriv s b hb
  · exact Input2LowQScalOff626.q02_deriv k b hb
  · exact Input2LowQScalOff626.q03_deriv s b hb
  · exact Input2LowQScalOff626.q01_deriv s b hb
  · exact Input2LowQScalDiag626.q11_deriv k b hb
  · exact Input2LowQScalOff626.q03_deriv s b hb
  · exact Input2LowQScalOff626.q13_deriv k b hb
  · exact Input2LowQScalOff626.q02_deriv k b hb
  · exact Input2LowQScalOff626.q03_deriv s b hb
  · exact Input2LowQScalDiag626.q22_deriv k b hb
  · exact Input2LowQScalOff626.q23_deriv s b hb
  · exact Input2LowQScalOff626.q03_deriv s b hb
  · exact Input2LowQScalOff626.q13_deriv k b hb
  · exact Input2LowQScalOff626.q23_deriv s b hb
  · exact Input2LowQScalDiag626.q33_deriv k b hb

theorem entries_cont (k s : Real) :
    forall i j, ContinuousOn (fQp k s i j) (Set.Ioo (0 : Real) 1) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Input2LowQScalCont626.c00 k
  · exact Input2LowQScalCont626.c01 s
  · exact Input2LowQScalCont626.c02 k
  · exact Input2LowQScalCont626.c03 s
  · exact Input2LowQScalCont626.c01 s
  · exact Input2LowQScalCont626.c11 k
  · exact Input2LowQScalCont626.c03 s
  · exact Input2LowQScalCont626.c13 k
  · exact Input2LowQScalCont626.c02 k
  · exact Input2LowQScalCont626.c03 s
  · exact Input2LowQScalCont626.c22 k
  · exact Input2LowQScalCont626.c23 s
  · exact Input2LowQScalCont626.c03 s
  · exact Input2LowQScalCont626.c13 k
  · exact Input2LowQScalCont626.c23 s
  · exact Input2LowQScalCont626.c33 k

theorem entries_symm (k s : Real) : forall b i j, fQ k s i j b = fQ k s j i b := by
  intro b i j
  fin_cases i <;> fin_cases j <;> rfl

theorem low_Q (k s : ℝ) :
    ∃ Q Qp : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4),
      (∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)), Q b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((fQ k s i j b : ℝ) : ℂ) * x j)) ∧
      (∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)), Qp b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((fQp k s i j b : ℝ) : ℂ) * x j)) ∧
      ContinuousOn Qp (Set.Ioo 0 1) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Qp b) b) ∧
      (∀ (b : ℝ) (x y : EuclideanSpace ℂ (Fin 4)), (⟪Q b x, y⟫_ℂ).re = (⟪x, Q b y⟫_ℂ).re)  := by
  obtain ⟨Q, hQ⟩ := Input2B4ShiftGen601.exists_family (fQ k s)
  obtain ⟨Qp, hQp⟩ := Input2B4ShiftGen601.exists_family (fQp k s)
  exact ⟨Q, Qp, hQ, hQp,
    Input2B4ShiftGen601.family_continuousOn (fQp k s) Qp hQp _ (entries_cont k s),
    fun b hb => Input2B4ShiftGen601.family_hasDerivAt (fQ k s) (fQp k s) Q Qp hQ hQp b (entries_deriv k s b hb),
    Input2B4ShiftGen601.family_re_symm (fQ k s) Q hQ (entries_symm k s)⟩
end Input2LowQCalculus1654
