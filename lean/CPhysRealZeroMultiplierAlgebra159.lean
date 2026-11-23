import CPhysLiteralOutputSquare140
import CPhysRealZeroDomainInclusion107
import CPhysDomainInteriorSmooth106
import CPhysLiteralCurrentDerivative140

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRealZeroMultiplierAlgebra159
open KWCPhys363

noncomputable def quad (A : Mat24) (u v : R24) : ℝ := u ⬝ᵥ (A *ᵥ v)

theorem extend_real (g : P0) (t : ℝ) (i : Fin 24) :
    ((extend (realInclusion g) t i).re : ℂ) = extend (realInclusion g) t i := by
  unfold extend
  split_ifs <;> simp [realInclusion]

theorem profile_derivative (g : P0) (hg : D0r g) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) (i : Fin 24) :
    HasDerivAt (fun t => (extend (realInclusion g) t i).re)
      (heightDeriv (realInclusion g) h i).re h := by
  have hd : DifferentiableAt ℝ (extend (realInclusion g)) h :=
    ((CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior 0 _
      (CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg)).contDiffAt
      (Ioo_mem_nhds h0 h1)).differentiableAt (by exact_mod_cast le_top)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt h
    (differentiableAt_pi.1 hd i).hasDerivAt

theorem derivative_real (g : P0) (hg : D0r g) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) (i : Fin 24) :
    ((heightDeriv (realInclusion g) h i).re : ℂ) = heightDeriv (realInclusion g) h i := by
  have hr := (profile_derivative g hg h h0 h1 i).ofReal_comp
  have heq : (fun t => ((extend (realInclusion g) t i).re : ℂ)) =
      (fun t => extend (realInclusion g) t i) := funext (fun t => extend_real g t i)
  rw [heq] at hr
  exact hr.deriv.symm

theorem square_real (v : R24) : square (fun i => (v i : ℂ)) = v ⬝ᵥ v := by
  rw [CPhysLiteralOutputSquare140.square_eq]
  simp [dotProduct, Complex.star_def, ← Complex.ofReal_mul, ← Complex.ofReal_sum]

theorem quad_lift (A : Mat24) (u v : R24) :
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (u i : ℂ) * (A i j : ℂ) * (v j : ℂ)).re = quad A u v := by
  simp [quad, dotProduct, Matrix.mulVec, Complex.star_def, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Finset.mul_sum, mul_assoc]

theorem quad_add (A B : Mat24) (u v : R24) :
    quad (A + B) u v = quad A u v + quad B u v := by
  simp [quad, Matrix.add_mulVec, dotProduct_add]

theorem quad_sub (A B : Mat24) (u v : R24) :
    quad (A - B) u v = quad A u v - quad B u v := by
  simp [quad, Matrix.sub_mulVec, dotProduct_sub]

theorem quad_smul (c : ℝ) (A : Mat24) (u v : R24) :
    quad (c • A) u v = c * quad A u v := by
  simp [quad, Matrix.smul_mulVec_assoc, dotProduct_smul]

theorem quad_one (u : R24) : quad 1 u u = u ⬝ᵥ u := by
  simp [quad]

theorem quad_sym (A : Mat24) (hA : A.transpose = A) (u v : R24) :
    quad A u v = quad A v u := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hij := congrFun (congrFun hA i) j
  simp only [Matrix.transpose_apply] at hij
  rw [hij]
  ring

theorem correction_current (r : ℝ → R24) (d : R24) (Q : ℝ → Mat24)
    (Qp : Mat24) (h : ℝ) (hr : ∀ i, HasDerivAt (fun t => r t i) (d i) h)
    (hQ : ∀ i j, HasDerivAt (fun t => Q t i j) (Qp i j) h)
    (hsym : (Q h).transpose = Q h) :
    HasDerivAt (fun t => quad (Q t) (r t) (r t))
      (2 * quad (Q h) d (r h) + quad Qp (r h) (r h)) h := by
  have ht : ∀ i j, HasDerivAt (fun t => r t i * Q t i j * r t j)
      ((d i * Q h i j + r h i * Qp i j) * r h j +
        r h i * Q h i j * d j) h := fun i j => ((hr i).mul (hQ i j)).mul (hr j)
  have hs := HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.sum (fun j (_ : j ∈ Finset.univ) => ht i j))
  simp only [mul_assoc] at hs
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] at ⊢
  refine hs.congr_deriv ?_
  simp only [mul_add, Finset.sum_add_distrib]
  have hx : (∑ i : Fin 24, ∑ j : Fin 24, r h i * (Q h i j * d j)) =
      ∑ i : Fin 24, ∑ j : Fin 24, d i * (Q h i j * r h j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hij := congrFun (congrFun hsym i) j
    simp only [Matrix.transpose_apply] at hij
    rw [hij]
    ring
  rw [hx]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

end CPhysRealZeroMultiplierAlgebra159
