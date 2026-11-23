import Input2AngularExteriorPointwise
import Input2L4Cplx604
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace Input2CorrectedAngular
open Input2AngularForm

noncomputable def delta (b r : ℝ) (G : M) : M := (b*r) • G

noncomputable def corrected (k b r s : ℝ) (G Hp : M) : M :=
  let W := tabW k b r s
  let D := delta b r G
  tabB k b r s + Hp - (Wᵀ*D + Dᵀ*W + Dᵀ*D)

theorem corrected_symmetric (k b r s : ℝ) (G Hp : M) (hHp : Hpᵀ=Hp) :
    (corrected k b r s G Hp)ᵀ = corrected k b r s G Hp := by
  have hB : (tabB k b r s)ᵀ = tabB k b r s := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [corrected,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,hB,hHp]
  abel

private theorem scalar_table (k b r s : ℝ) : tabS k b r s = r • (1 : M) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [tabS, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]

private theorem shift_matrix (k b r s : ℝ) : tabP k b r s = tabB k b r s + (9/16 : ℝ) • (1:M) := by
  ext i j
  rw [shift_entry]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

private theorem act_shift (P : M) (x : F) :
    act (P+(9/16 : ℝ) • (1:M)) x = act P x+(9/16 : ℝ) • x := by
  apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
  funext i
  change (∑ j, ((P+(9/16 : ℝ) • (1:M)) i j : ℂ)*x j) = (∑ j, (P i j : ℂ)*x j)+(9/16 : ℝ) • x i
  fin_cases i <;> simp [Fin.sum_univ_four, Matrix.one_apply,Complex.real_smul] <;> ring

private theorem self_shift (x : F) : (⟪x,(9/16 : ℝ) • x⟫_ℂ).re = (9/16 : ℝ)*‖x‖^2 := by
  calc _ = ⟪x,(9/16 : ℝ) • x⟫_ℝ := (real_inner_eq_re_inner ℂ x _).symm
       _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem pointwise (k b r s : ℝ) (G Hp : M) (hb : 0<b) (hr : 0<r) (hr2 : r^2=1-b^2) (hs : s^2=2)
    (hpsd : ∀ v : Fin 4 → ℝ, 0 ≤ ∑ i, ∑ j, corrected k b r s G Hp i j * v i * v j) (x y : F) :
    (9/16 : ℝ)*‖x‖^2 +
      (2*(⟪y,act (tabQ k b r s - (b*(1-b^2)) • G) x⟫_ℂ).re +
       (⟪x,act (tabQp k b r s - Hp) x⟫_ℂ).re) ≤
       ‖act (tabA k b r s) y + act (tabV k b r s) x‖^2 := by
  let A := tabA k b r s
  let V := tabV k b r s
  let S := tabS k b r s
  let W := tabW k b r s
  let P := corrected k b r s G Hp
  let D := delta b r G
  let Q := tabQ k b r s
  let Qp := tabQp k b r s
  obtain ⟨h1,h2⟩ := Input2L4CoeffA612.l4_coeff_a k b r s hb hr hr2 hs A V S W Q rfl rfl rfl rfl rfl
  have h3 : Vᵀ*V = Wᵀ*W + tabP k b r s + Qp := by
    apply Matrix.ext; intro i j
    fin_cases i
    · exact Input2L4CoeffB01612.l4_coeff_b01 k b r s hb hr hr2 hs V W _ Qp rfl rfl rfl rfl 0 j (Or.inl rfl)
    · exact Input2L4CoeffB01612.l4_coeff_b01 k b r s hb hr hr2 hs V W _ Qp rfl rfl rfl rfl 1 j (Or.inr rfl)
    · exact Input2L4CoeffB23612.l4_coeff_b23 k b r s hb hr hr2 hs V W _ Qp rfl rfl rfl rfl 2 j (Or.inl rfl)
    · exact Input2L4CoeffB23612.l4_coeff_b23 k b r s hb hr hr2 hs V W _ Qp rfl rfl rfl rfl 3 j (Or.inr rfl)
  have hSD : Sᵀ*D = (b*(1-b^2)) • G := by
    dsimp only [S,D,delta]; rw [scalar_table]
    simp only [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
    congr 1
    linear_combination b*hr2
  have h2' : Aᵀ*V = Sᵀ*(W+D) + (Q-(b*(1-b^2)) • G) := by
    rw [h2,Matrix.mul_add,hSD]; abel
  have h3' : Vᵀ*V = (W+D)ᵀ*(W+D) + (P + (9/16:ℝ) • (1:M)) + (Qp-Hp) := by
    rw [h3,shift_matrix,Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    dsimp only [P,corrected,W,D]
    abel
  have h : ‖act A y + act V x‖^2 = ‖act S y + act (W+D) x‖^2 +
      (⟪x,act (P+(9/16:ℝ) • (1:M)) x⟫_ℂ).re + 2*(⟪y,act (Q-(b*(1-b^2)) • G) x⟫_ℂ).re +
      (⟪x,act (Qp-Hp) x⟫_ℂ).re :=
    Input2L4Id604.l4_hid A V S (W+D) (P+(9/16:ℝ) • (1:M)) _ _ h1 h2' h3' x y
  have hp : 0 ≤ (⟪x,act P x⟫_ℂ).re := by
    unfold act
    rw [Input2L4Cplx604.re_inner_real_matrix P x x]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    exact add_nonneg (hpsd (fun i => (x i).re)) (hpsd (fun i => (x i).im))
  rw [act_shift,inner_add_right,Complex.add_re,self_shift] at h
  change (9/16 : ℝ)*‖x‖^2 + (2*(⟪y,act (Q-(b*(1-b^2)) • G) x⟫_ℂ).re +
       (⟪x,act (Qp-Hp) x⟫_ℂ).re) ≤ ‖act A y + act V x‖^2
  linarith only [h,hp,sq_nonneg ‖act S y + act (W+D) x‖]

end Input2CorrectedAngular
