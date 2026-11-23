import Input3SpectralAction
import Input3SourceFTC
import Input3TangentialDerivative

open KWTargetPerturbation GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump Input3SourceHeight
open Input3FiniteSourceAction MeasureTheory Set Filter
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace Input3SourceInverse

def applied (i : Fin 5) (n : Lattice) (y : ℝ) (g : ℝ → V) (k : Fin 24) :=
  (if i=4 then g y k else 0) + ∫ s in Ioo (0:ℝ) 4, modeTerm i n y g k s

theorem tangential (j : Fin 3) (n : Lattice) (y : ℝ) (g : ℝ → V) (k : Fin 24) :
    applied j.succ.castSucc n y g k = (Complex.I * ((y*xi n j:ℝ):ℂ)) *
      ∫ s in Ioo (0:ℝ) 4, modeTerm 0 n y g k s := by
  have h (s : ℝ) : modeTerm j.succ.castSucc n y g k s =
      (Complex.I * ((y*xi n j:ℝ):ℂ)) * modeTerm 0 n y g k s := by
    have hM : coeff j.succ.castSucc y s n =
        (Complex.I * ((y*xi n j:ℝ):ℂ)) • coeff 0 y s n := by
      ext a b; exact Input3TangentialDerivative.coefficient_derivative_row j y s n a b
    rw [modeTerm,hM,Matrix.smul_mulVec_assoc,Pi.smul_apply,smul_eq_mul,modeTerm]; ring
  have hj : j.succ.castSucc ≠ (4:Fin 5) := Fin.ne_of_lt (Fin.castSucc_lt_last j.succ)
  unfold applied
  simp_rw [h,integral_const_mul,if_neg hj,zero_add]

theorem normal (n : Lattice) (y : ℝ) (g : ℝ → V) (k : Fin 24)
    (hI : ∀ l, IntegrableOn (modeTerm 0 n y g l) (Ioo 0 4)) :
    applied 4 n y g k = g y k + ((Ac + (y:ℂ) • Hn n) *ᵥ
      (fun l => ∫ s in Ioo (0:ℝ) 4, modeTerm 0 n y g l s)) k := by
  let A := Ac + (y:ℂ) • Hn n
  have h (s : ℝ) : modeTerm 4 n y g k s = ∑ l, A k l * modeTerm 0 n y g l s := by
    have e : coeff 4 y s n = A * coeff 0 y s n := by simp [A,coeff,mult]
    simp only [modeTerm,e,← Matrix.mulVec_mulVec]
    change ((s⁻¹:ℝ):ℂ) * (∑ l, A k l * _) = ∑ l, A k l * (((s⁻¹:ℝ):ℂ)*_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  simp only [applied,if_pos rfl,h,integral_finset_sum Finset.univ (fun l _ => (hI l).const_mul (A k l)),
    integral_const_mul]
  rfl

theorem normal_rhs (n : Lattice) (u g : ℝ → V) {y : ℝ} (hy : 0 < y) (k : Fin 24) :
    g y k + ((Ac+(y:ℂ) • Hn n) *ᵥ u y) k = (y:ℂ) * rhs n u g y k := by
  have hz : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  simp only [rhs,generator,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_inv]
  field_simp; ring

/-- The same recovered value has the three genuine positive-phase tangential
multipliers and the ordinary height derivative, including its contact source. -/
theorem all_rows_of_value (n : Lattice) (u g : ℝ → V) {y : ℝ} (hy : 0 < y)
    (hd : ∀ k, HasDerivAt (fun s => u s k) (rhs n u g y k) y)
    (hI : ∀ k, IntegrableOn (modeTerm 0 n y g k) (Ioo 0 4))
    (hV : ∀ k, (∫ s in Ioo (0:ℝ) 4, modeTerm 0 n y g k s) = u y k) :
    (∀ k, applied 0 n y g k = u y k) ∧
    (∀ j : Fin 3, ∀ k, applied j.succ.castSucc n y g k = (Complex.I * ((y*xi n j:ℝ):ℂ)) * u y k) ∧
    (∀ k, applied 4 n y g k = (y:ℂ) * deriv (fun t => u t k) y) := by
  refine ⟨fun k => by simpa [applied] using hV k, fun j k => by rw [tangential,hV], fun k => ?_⟩
  rw [normal n y g k hI,show (fun l => ∫ s in Ioo (0:ℝ) 4, modeTerm 0 n y g l s) = u y from funext hV,
    normal_rhs n u g hy k,(hd k).deriv]

end Input3SourceInverse
