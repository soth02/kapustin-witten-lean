import RIData
import RIFinite
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557Row02RIPolynomial307

theorem gi_mem (t : Fin 10) : (gi t).val ∈ idx 2 := by
  fin_cases t <;> decide +kernel
theorem gi_pos (t : Fin 10) : (idx 2).idxOf (gi t).val = t.val := by
  fin_cases t <;> decide +kernel
theorem gi_nonmember : ∀ t : Fin 10, gi t ≠ 0 := by
  intro t; fin_cases t <;> decide +kernel

theorem cj_same (l : Fin 8) (i j : Fin 48)
    (hi : i.val ∈ idx 2) (hj : j.val ∈ idx 2) :
    Cj l i j = ((((((raw 2).getD l.val []).getD ((idx 2).idxOf i.val) []).getD
      ((idx 2).idxOf j.val) 0) : ℚ) : ℝ) := by
  unfold Cj
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · rw [if_pos ⟨hi,hj⟩]
  · intro b _ hb
    apply if_neg
    intro h
    exact CPhysUnit557DenseRows02QSide275.idx_disjoint b 2 hb i.val h.1 hi
  · simp

theorem cj_out (l : Fin 8) (i j : Fin 48)
    (hi : i.val ∈ idx 2) (hj : j.val ∉ idx 2) : Cj l i j = 0 := by
  unfold Cj
  apply Finset.sum_eq_zero
  intro b _
  apply if_neg
  intro h
  by_cases hb : b = 2
  · subst b
    exact hj h.2
  · exact CPhysUnit557DenseRows02QSide275.idx_disjoint b 2 hb i.val h.1 hi

theorem a_on (z : ℝ) (u v : Fin 10) : A48 z (gi u) (gi v) = ap z u.val v.val := by
  simp only [A48, ap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [cj_same l (gi u) (gi v) (gi_mem u) (gi_mem v), gi_pos, gi_pos]

theorem b_on (z : ℝ) (u v : Fin 10) : B48 z (gi u) (gi v) = bp z u.val v.val := by
  simp only [B48, bp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [cj_same l (gi u) (gi v) (gi_mem u) (gi_mem v), gi_pos, gi_pos]

theorem a_out (z : ℝ) (u : Fin 10) (j : Fin 48) (hj : j.val ∉ idx 2) :
    A48 z (gi u) j = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro l _
  rw [cj_out l (gi u) j (gi_mem u) hj, mul_zero]

theorem sum_group (f : Fin 48 → ℝ) (hf : ∀ j, j.val ∉ idx 2 → f j = 0) :
    ∑ j : Fin 48, f j = ∑ t : Fin 10, f (gi t) := by
  have hinj : Function.Injective gi := by decide +kernel
  have hm : ∀ j : Fin 48, j ∈ Finset.univ.image gi ↔ j.val ∈ idx 2 := by decide +kernel
  calc
    ∑ j : Fin 48, f j = ∑ j ∈ Finset.univ.image gi, f j := by
      symm
      apply Finset.sum_subset (by intro j _; exact Finset.mem_univ j)
      intro j _ hj
      exact hf j (fun h => hj ((hm j).mpr h))
    _ = ∑ t : Fin 10, f (gi t) := Finset.sum_image (fun a _ b _ h => hinj h)

theorem aa_on (z : ℝ) (c : Fin 10) :
    (A48 z * A48 z) 2 (gi c) = ∑ t : Fin 10, ap z 0 t.val * ap z t.val c.val := by
  rw [Matrix.mul_apply, sum_group _ (fun j hj => by
    rw [show (2 : Fin 48) = gi 0 from rfl, a_out z 0 j hj, zero_mul])]
  apply Finset.sum_congr rfl
  intro t _
  rw [show (2 : Fin 48) = gi 0 from rfl, a_on, a_on]
  rfl

theorem al_on (z : ℝ) (c : Fin 10) :
    (A48 z * Λ) 2 (gi c) = ∑ t : Fin 10, ap z 0 t.val * Λ (gi t) (gi c) := by
  rw [Matrix.mul_apply, sum_group _ (fun j hj => by
    rw [show (2 : Fin 48) = gi 0 from rfl, a_out z 0 j hj, zero_mul])]
  apply Finset.sum_congr rfl
  intro t _
  rw [show (2 : Fin 48) = gi 0 from rfl, a_on]
  rfl

theorem rho_lift_ri (T : Mat24) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift T) (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [ CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]

theorem rho_ll_ri (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [ CPhysOutputHermitianSymmetries134.lift, Matrix.mul_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe]

theorem rho_il_ri (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -L r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [ Gc, CPhysOutputHermitianSymmetries134.lift, Matrix.mul_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.mul_re, Complex.mul_im, Matrix.one_apply, ite_mul, apply_ite]

end CPhysUnit557Row02RIPolynomial307
