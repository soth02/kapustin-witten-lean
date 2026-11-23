import CPhysOutputHermitianSymmetries134
import CPhysDomainInteriorSmooth106
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysLiteralCurrentDerivative140
open KWCPhys363

/-! Helper lemmas: entrywise differentiability of matrix-valued functions of the
height, closed under the matrix operations used in the literal current. -/

theorem entry_add {f g : ℝ → Mat24} {x : ℝ}
    (hf : ∀ i j, DifferentiableAt ℝ (fun u => f u i j) x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun u => g u i j) x) :
    ∀ i j, DifferentiableAt ℝ (fun u => (f u + g u) i j) x := fun i j => by
  simp only [Matrix.add_apply]; exact (hf i j).add (hg i j)

theorem entry_sub {f g : ℝ → Mat24} {x : ℝ}
    (hf : ∀ i j, DifferentiableAt ℝ (fun u => f u i j) x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun u => g u i j) x) :
    ∀ i j, DifferentiableAt ℝ (fun u => (f u - g u) i j) x := fun i j => by
  simp only [Matrix.sub_apply]; exact (hf i j).sub (hg i j)

theorem entry_mul {f g : ℝ → Mat24} {x : ℝ}
    (hf : ∀ i j, DifferentiableAt ℝ (fun u => f u i j) x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun u => g u i j) x) :
    ∀ i j, DifferentiableAt ℝ (fun u => (f u * g u) i j) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.sum fun k _ => (hf i k).mul (hg k j)

theorem entry_smul {c : ℝ → ℝ} {f : ℝ → Mat24} {x : ℝ}
    (hc : DifferentiableAt ℝ c x)
    (hf : ∀ i j, DifferentiableAt ℝ (fun u => f u i j) x) :
    ∀ i j, DifferentiableAt ℝ (fun u => (c u • f u) i j) x := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]; exact hc.mul (hf i j)

theorem entry_const (A : Mat24) (x : ℝ) :
    ∀ i j, DifferentiableAt ℝ (fun _ : ℝ => A i j) x := fun _ _ =>
  differentiableAt_const _

theorem entry_transpose {f : ℝ → Mat24} {x : ℝ}
    (hf : ∀ i j, DifferentiableAt ℝ (fun u => f u i j) x) :
    ∀ i j, DifferentiableAt ℝ (fun u => (f u).transpose i j) x := fun i j => by
  simp only [Matrix.transpose_apply]; exact hf j i

theorem s_differentiableAt (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    DifferentiableAt ℝ s h := by
  have hp : (1 - h ^ 2 : ℝ) ≠ 0 := by nlinarith
  show DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (1 - u ^ 2)) h
  exact (show DifferentiableAt ℝ (fun u : ℝ => 1 - u ^ 2) h by fun_prop).sqrt hp

theorem a_differentiableAt (h : ℝ) : DifferentiableAt ℝ a h := by
  show DifferentiableAt ℝ (fun u : ℝ => -2 * (1 - u ^ 2) / (1 + u ^ 2 / 3)) h
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)

theorem M_entry (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ i j, DifferentiableAt ℝ (fun u => M u i j) h :=
  entry_add (entry_smul differentiableAt_id (entry_const 1 h))
    (entry_smul (s_differentiableAt h hh0 hh1) (entry_const X h))

theorem C_entry (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ i j, DifferentiableAt ℝ (fun u => C u i j) h :=
  entry_smul ((s_differentiableAt h hh0 hh1).inv
    (CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1)) (entry_const Y h)

theorem V0_entry (h : ℝ) (hh0 : 0 < h) :
    ∀ i j, DifferentiableAt ℝ (fun u => V0 u i j) h := by
  have hden : h * (1 + h ^ 2 / 3) ≠ 0 := mul_ne_zero hh0.ne' (by positivity)
  have h1 : DifferentiableAt ℝ (fun u : ℝ => (1 - u ^ 2) / (u * (1 + u ^ 2 / 3))) h :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) hden
  have h2 : DifferentiableAt ℝ (fun u : ℝ => (1 + 3 * u ^ 2) / (u * (1 + u ^ 2 / 3))) h :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) hden
  exact entry_add (entry_smul h1 (entry_const _ h)) (entry_smul h2 (entry_const _ h))

theorem B_entry (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ i j, DifferentiableAt ℝ (fun u => ((M u).transpose * C u) i j) h :=
  entry_mul (entry_transpose (M_entry h hh0 hh1)) (C_entry h hh0 hh1)

theorem R_entry (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ i j, DifferentiableAt ℝ (fun u => ((M u).transpose * C u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)) i j) h :=
  entry_sub (entry_add (entry_mul (B_entry h hh0 hh1)
      (entry_add (entry_const G h) (entry_smul (a_differentiableAt h) (entry_const L h))))
    (entry_mul (entry_transpose (M_entry h hh0 hh1)) (V0_entry h hh0)))
    (entry_const _ h)

theorem ofReal_differentiableAt {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun u => (f u : ℂ)) x :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

theorem star_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u => star (f u)) (star f') x := by
  have := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf
  simpa [Function.comp_def, Complex.conjCLE_apply] using this

theorem literal_current_hasDerivAt
    (n : ℤ) (g : P) (hg : Dn n g)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u)
    let J : ℝ → ℝ := fun u =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g u i) * K u i j * extend g u j).re
    HasDerivAt J
      (2 * (∑ i : Fin 24, ∑ j : Fin 24,
        star (heightDeriv g h i) * K h i j * extend g h j).re +
        (∑ i : Fin 24, ∑ j : Fin 24,
          star (extend g h i) * (deriv (fun u : ℝ => K u i j) h) *
            extend g h j).re) h := by
  intro B R Z Xc K J
  have EB : ∀ i j, DifferentiableAt ℝ (fun u => B u i j) h := B_entry h hh0 hh1
  have ER : ∀ i j, DifferentiableAt ℝ (fun u => R u i j) h := R_entry h hh0 hh1
  have hs := s_differentiableAt h hh0 hh1
  have hK : ∀ i j, DifferentiableAt ℝ (fun u => K u i j) h := fun i j => by
    have hZ : ∀ k, DifferentiableAt ℝ (fun u => Z u k j) h := fun k =>
      (ofReal_differentiableAt (ER k j)).add
        ((ofReal_differentiableAt (EB k j)).const_mul _)
    show DifferentiableAt ℝ (fun u => ((s u : ℂ) • (Xc * Z u)) i j) h
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact (ofReal_differentiableAt hs).mul
      (DifferentiableAt.sum fun k _ => (hZ k).const_mul _)
  -- coordinate derivatives of the actual profile, from interior smoothness
  have hd : DifferentiableAt ℝ (extend g) h :=
    ((CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg).contDiffAt
      (Ioo_mem_nhds hh0 hh1)).differentiableAt (by exact_mod_cast le_top)
  have he : ∀ i, HasDerivAt (fun u => extend g u i) (heightDeriv g h i) h := fun i =>
    (differentiableAt_pi.1 hd i).hasDerivAt
  have hterm : ∀ i j, HasDerivAt (fun u => star (extend g u i) * K u i j * extend g u j)
      ((star (heightDeriv g h i) * K h i j +
          star (extend g h i) * deriv (fun u => K u i j) h) * extend g h j +
        star (extend g h i) * K h i j * heightDeriv g h j) h := fun i j =>
    ((star_hasDerivAt (he i)).mul (hK i j).hasDerivAt).mul (he j)
  have hsum : HasDerivAt (fun u => ∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g u i) * K u i j * extend g u j)
      (∑ i : Fin 24, ∑ j : Fin 24,
        ((star (heightDeriv g h i) * K h i j +
          star (extend g h i) * deriv (fun u => K u i j) h) * extend g h j +
        star (extend g h i) * K h i j * heightDeriv g h j)) h :=
    HasDerivAt.sum fun i _ => HasDerivAt.sum fun j _ => hterm i j
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt h hsum
  simp only [Function.comp_def, Complex.reCLM_apply] at hre
  -- Hermitian symmetry of the literal current coefficient (accepted HKS)
  have hKH : (K h).conjTranspose = K h :=
    CPhysOutputHermitianSymmetries134.literal_current_hermitian n h hh0 hh1
  have hherm : ∀ i j, star (K h i j) = K h j i := fun i j => by
    have := congrFun (congrFun hKH j) i
    rwa [Matrix.conjTranspose_apply] at this
  have hstar : star (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * K h i j * heightDeriv g h j) =
      ∑ i : Fin 24, ∑ j : Fin 24,
        star (heightDeriv g h i) * K h i j * extend g h j := by
    simp only [star_sum, star_mul', star_star, hherm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h31 : (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * K h i j * heightDeriv g h j).re =
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (heightDeriv g h i) * K h i j * extend g h j).re := by
    rw [← hstar]; exact (Complex.conj_re _).symm
  refine hre.congr_deriv ?_
  simp only [add_mul, Finset.sum_add_distrib, Complex.add_re]
  linarith
end CPhysLiteralCurrentDerivative140
