import Input3SeparatedKernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open scoped BigOperators
open Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159

namespace Input3TangentialDerivative

noncomputable def line (r : Tangent) (j : Fin 3) (t : ℝ) : Tangent := r + Pi.single j t

private theorem phase_derivative (n : Lattice) (r : Tangent) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ephase (line r j u) n)
      (ephase (line r j t) n * ((xi n j : ℂ) * Complex.I)) t := by
  have dot (u : ℝ) :
      (∑ a : Fin 3, (n a : ℝ) * (line r j u : Tangent) a) =
        (∑ a : Fin 3, (n a : ℝ) * r a) + (n j : ℝ) * u := by
    simp [line, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]
  simp only [ephase, dot]
  have h := (((hasDerivAt_id t).const_mul (n j : ℝ)).const_add
    (∑ a : Fin 3, (n a : ℝ) * r a)).const_mul (Real.pi / 3)
  simpa [xi, mul_assoc] using (h.ofReal_comp.mul_const Complex.I).cexp

theorem coefficient_derivative_row (j : Fin 3) (y s : ℝ) (n : Lattice) (k l : Fin 24) :
    coeff j.succ.castSucc y s n k l =
      (Complex.I * ((y * xi n j : ℝ) : ℂ)) * coeff 0 y s n k l := by
  fin_cases j <;> simp [coeff, mult, Matrix.smul_apply]

attribute [local irreducible] line

private theorem scaled_mode_derivative (j : Fin 3) {y : ℝ} (hy : 0 < y)
    (r : Tangent) (n : Lattice) (A B : ℂ)
    (hAB : B = (Complex.I * ((y * xi n j : ℝ) : ℂ)) * A) (u : ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 216 : ℂ) *
        (ephase (line r j t) n * A))
      ((y : ℂ)⁻¹ * ((1 / 216 : ℂ) *
        (ephase (line r j u) n * B))) u := by
  have hz : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  convert ((phase_derivative n r j u).mul_const A).const_mul
    (1 / 216 : ℂ) using 1
  rw [hAB, Complex.ofReal_mul]
  field_simp
  ring

private theorem scaled_sum {v : Lattice → ℂ} {S : ℂ} (h : HasSum v S) (a : ℝ) :
    HasSum (fun n => (a : ℂ)⁻¹ * v n) ((a⁻¹ : ℝ) • S) := by
  simpa only [Complex.real_smul, Complex.ofReal_inv] using h.mul_left (a : ℂ)⁻¹

private theorem differentiate_series (f g : Lattice → ℝ → ℂ) (F D : ℝ → ℂ)
    (w : Lattice → ℝ) (hs : Summable w) (h : ∀ n u, HasDerivAt (f n) (g n u) u)
    (hb : ∀ n u, ‖g n u‖ ≤ w n) (hf : ∀ u, HasSum (fun n => f n u) (F u))
    (hg : ∀ u, HasSum (fun n => g n u) (D u)) (t : ℝ) : HasDerivAt F (D t) t := by
  have hd := hasDerivAt_tsum (g := f) (g' := g) (y₀ := 0) hs h hb (hf 0).summable t
  have heq : (fun u => ∑' n, f n u) = F := funext (fun u => (hf u).tsum_eq)
  rwa [heq, (hg t).tsum_eq] at hd

private theorem fourier_derivative (j : Fin 3) {y : ℝ} (hy : 0 < y)
    (r : Tangent) (A B : Lattice → ℂ) (F D : Tangent → ℂ)
    (hAB : ∀ n, B n = (Complex.I * ((y * xi n j : ℝ) : ℂ)) * A n)
    (hB : Summable (fun n => ‖B n‖))
    (hF : ∀ v, HasSum (fun n => (1/216 : ℂ) * (ephase v n * A n)) (F v))
    (hD : ∀ v, HasSum (fun n => (1/216 : ℂ) * (ephase v n * B n)) (D v))
    (t : ℝ) : HasDerivAt (fun u => F (line r j u))
      ((y⁻¹ : ℝ) • D (line r j t)) t := by
  let f (n : Lattice) (u : ℝ) :=
    (1 / 216 : ℂ) * (ephase (line r j u) n * A n)
  let g (n : Lattice) (u : ℝ) :=
    (y : ℂ)⁻¹ * ((1 / 216 : ℂ) *
      (ephase (line r j u) n * B n))
  have hder (n : Lattice) (u : ℝ) : HasDerivAt (f n) (g n u) u :=
    scaled_mode_derivative j hy r n (A n) (B n) (hAB n) u
  have hmaj := (hB.mul_left ‖(1 / 216 : ℂ)‖).mul_left ‖(y : ℂ)⁻¹‖
  have hb (n : Lattice) (u : ℝ) :
      ‖g n u‖ ≤ ‖(y : ℂ)⁻¹‖ * (‖(1 / 216 : ℂ)‖ * ‖B n‖) := by
    simp only [g, norm_mul, phase_norm, one_mul, le_refl]
  exact differentiate_series f g (fun u => F (line r j u))
    (fun u => (y⁻¹ : ℝ) • D (line r j u))
    (fun n => ‖(y : ℂ)⁻¹‖ * (‖(1/216 : ℂ)‖ * ‖B n‖))
    hmaj hder hb (fun u => hF (line r j u))
    (fun u => scaled_sum (hD (line r j u)) y) t

attribute [local irreducible] kernel coeff

/-- Differentiate along a horizontal coordinate at unequal interior heights.
The original row carries a factor y; the derivative of row zero carries y⁻¹. -/
theorem separated (j : Fin 3) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s)
    (r : Tangent) (k l : Fin 24) (t : ℝ) :
    HasDerivAt (fun u : ℝ => kernel 0 y s (line r j u) k l)
      ((y⁻¹ : ℝ) • kernel j.succ.castSucc y s (line r j t) k l) t := by
  refine fourier_derivative j hy r (fun n => coeff 0 y s n k l)
    (fun n => coeff j.succ.castSucc y s n k l)
    (fun v => kernel 0 y s v k l)
    (fun v => kernel j.succ.castSucc y s v k l)
    ?_ ?_ ?_ ?_ t
  · exact fun n => coefficient_derivative_row j y s n k l
  · exact summable_coeff j.succ.castSucc hy hy4 hs hs4 hne k l
  · exact entry_series 0 hy hy4 hs hs4 hne k l
  · exact entry_series j.succ.castSucc hy hy4 hs hs4 hne k l

end Input3TangentialDerivative
