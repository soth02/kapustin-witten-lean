import Input2PhysicalFourGap
import Input2RealMeridianSymmetry
import Input2MeridianGammaJet
set_option autoImplicit false
noncomputable section
open KWSzaHtail258
open scoped InnerProductSpace ComplexConjugate
namespace Input2ConeComparison

def sixFrame (a : Two) (x : Four) : CValue := twoEmbed a + fourEmbed x
def halfFrame (a : Two) (x : Four) (b : Two) (y : Four) : CValue :=
  sixFrame a x + starFibre (sixFrame b y)

private theorem pyth (u v : CValue) (h : ⟪u,v⟫_ℂ=0) : ‖u+v‖^2 = ‖u‖^2+‖v‖^2 := by
  simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v h

theorem cross_two_four (a : Two) (x : Four) : ⟪twoEmbed a, fourEmbed x⟫_ℂ=0 := by
  simp [PiLp.inner_apply,RCLike.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_eight,Fin.sum_univ_three,
    twoEmbed,fourEmbed,pack,twoRows,fourRows]
  ring_nf

theorem six_norm (a : Two) (x : Four) : ‖sixFrame a x‖^2 = 4*(‖a‖^2+‖x‖^2) := by
  rw [sixFrame,pyth _ _ (cross_two_four a x),norm_embedding,four_norm]
  ring

theorem six_star_orthogonal (a b : Two) (x y : Four) : ⟪sixFrame a x,starFibre (sixFrame b y)⟫_ℂ=0 := by
  simp [PiLp.inner_apply,RCLike.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_eight,Fin.sum_univ_three,
    sixFrame,twoEmbed,fourEmbed,pack,twoRows,fourRows,starFibre,starRows,rows]
  ring_nf
  simp [Complex.I_sq,Complex.ofReal_pow]
  ring

theorem half_norm (a b : Two) (x y : Four) :
    ‖halfFrame a x b y‖^2 = 4*(‖a‖^2+‖x‖^2+‖b‖^2+‖y‖^2) := by
  rw [halfFrame,pyth _ _ (six_star_orthogonal a b x y),star_norm,six_norm,six_norm]
  ring

def UpperRows (w : Rows) : Prop :=
  ∀ (i : Fin 8) (j : Fin 3), ((i=0 ∨ i=5 ∨ i=6 ∨ i=7) ↔ j=0) → w i j = 0

theorem half_upper (a b : Two) (x y : Four) : UpperRows (rows (halfFrame a x b y)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rows,halfFrame,sixFrame,twoEmbed,fourEmbed,pack,twoRows,
    fourRows,starFibre,starRows]

theorem upper_gamma_orthogonal (r b : ℝ) (u v : Rows) (hu : UpperRows u) (hv : UpperRows v) :
    ⟪pack u,pack (gammaRows r b v)⟫_ℂ=0 := by
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ _
  fin_cases i <;> fin_cases j
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 0 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 1 1 (by decide),hv 3 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 1 2 (by decide),hv 3 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 0 0 (by decide),hv 6 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 1 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 1 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 7 0 (by decide),hv 5 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 2 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 2 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 6 0 (by decide),hv 0 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 3 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 3 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 5 0 (by decide),hv 7 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 4 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 4 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 5 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 4 1 (by decide),hv 2 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 4 2 (by decide),hv 2 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 6 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 3 1 (by decide),hv 1 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 3 2 (by decide),hv 1 2 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hu 7 0 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 2 1 (by decide),hv 4 1 (by decide)]
  · simp [pack,gammaRows,dir0,dir2,RCLike.inner_apply,hv 2 2 (by decide),hv 4 2 (by decide)]

end Input2ConeComparison
#print axioms Input2ConeComparison.half_norm
