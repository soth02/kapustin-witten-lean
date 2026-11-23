import Input3CutCollarEnvelope
import Input3ValueEnvelope
open Set Filter GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel
open Input3AllPeriod Input3CorrectedColumns
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

theorem radius_nonneg (k : ℕ) (n : Lattice) : 0≤radius k n :=
  mul_nonneg (scale_pos k).le (Real.sqrt_nonneg _)

theorem radius_formula (k : ℕ) (n : Lattice) : Real.sqrt (∑ j : Fin 3, frequency k n j ^ 2)=radius k n := by
  rw [←radius_sq,Real.sqrt_sq (radius_nonneg ..)]

theorem lower_assembly (k : ℕ) (n : Lattice) (a : ℕ) (y s : ℝ) :
    let r := radius k n
    let T := ((r⁻¹:ℝ):ℂ) • ((-Complex.I) • ∑ j : Fin 3, (frequency k n j:ℂ) • Jc j)
    assemble n a (columns false r a y s)=
      ((Rp a (r*y)*Vm a (r*s)-Rp a (r*y)*Rm a (r*s)*qa a r:ℝ):ℂ) • Ec (a:ℤ) +
      ((-(Rp a (r*y)*Vp a (r*s))+Rp a (r*y)*Rp a (r*s)*qa a r:ℝ):ℂ) • (Ec (a:ℤ)*T) +
      ((Rm a (r*y)*Vm a (r*s)-Rm a (r*y)*Rm a (r*s)*qa a r:ℝ):ℂ) • (T*Ec (a:ℤ)) +
      ((-(Rm a (r*y)*Vp a (r*s))+Rm a (r*y)*Rp a (r*s)*qa a r:ℝ):ℂ) • Ec (-(a:ℤ)) := by
  dsimp only
  rw [show (((radius k n)⁻¹:ℝ):ℂ) • ((-Complex.I) • ∑ j : Fin 3, (frequency k n j:ℂ) • Jc j)=Tn n from direction k n]
  simp only [assemble,blk,columns,Bool.false_eq_true,if_false,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    outer,regular,decaying,sourceCovector,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring_nf

theorem curve_zero (k : ℕ) (n : Lattice) (a : ℕ) (y b : ℝ) :
    GmActualOrderedBlock207.blockCurve a y b false (frequency k n) 0 0 =
      assemble n a (columns false (radius k n) a y b) := by
  rw [lower_assembly]
  simp only [GmActualOrderedBlock207.blockCurve,ite_self,add_zero,radius_formula]
  rfl

theorem high (c : ℝ) (hc : 0<c) (hc2 : c<2) : ∃ C : ℝ, 0<C ∧ ∀ k n {y b : ℝ},
    c≤y → y≤b → c≤b → b≤4-c → 1≤radius k n →
    N (branch false k n y b)≤C*Real.exp (-(b-y)*radius k n/2) := by
  obtain ⟨D,hD,H⟩ := GmActualOrderedBlock207.block_estimate c hc hc2
  refine ⟨2*D,by positivity,?_⟩
  intro k n y b hy hyb hcb hb hL
  have hn : n≠0 := by
    intro he;subst n;norm_num [radius,lam,xi] at hL
  have h (a : ℕ) (ha : a=1 ∨ a=2) :
      N (assemble n a (columns false (radius k n) a y b))≤D*Real.exp (-(b-y)*radius k n/2) := by
    have hr : GmActualOrderedBlock207.radius (frequency k n)=radius k n := radius_formula ..
    have h := (H a ha y b hy (hyb.trans hb) hcb hb false hyb (frequency k n) 0 (hr.symm ▸ hL)).2 0 (by omega)
    rw [GmLatticeValues213.J_zero,curve_zero,pow_zero,mul_one,hr,
      abs_of_nonpos (sub_nonpos.mpr hyb),neg_sub,←neg_mul] at h
    exact h
  rw [branch,if_neg hn]
  exact (N_add ..).trans ((add_le_add (h 1 (Or.inl rfl)) (h 2 (Or.inr rfl))).trans_eq (by ring))

end Input3InteriorSmooth
