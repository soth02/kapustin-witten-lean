import Input3AllPeriodScalarRatio
open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns Input3CollarBlocks Input3CollarMatrix GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem block_ratios (n : Lattice) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2) {L z x : ℝ}
    (hL : 0<L) (hz : 0<z) (hzx : z≤x) (hx4 : x≤4) :
    N (assemble n a (columns true L a x z)) ≤ scalarConst a L*(z/x)*Psize a ∧
    N (assemble n a (columns false L a z x)) ≤ scalarConst a L*(z/x)*Psize a := by
  have pos (p q) := scalar_ratio p q a ha hL hz hzx hx4
  have neg (p q) : |(-((V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)))| ≤ scalarConst a L*(z/x) := by
    simpa only [abs_neg] using pos p q
  constructor
  · apply b_bound _ hn
    · convert pos true false using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
    · convert neg true true using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
    · convert pos false false using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
    · convert neg false true using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
  · apply b_bound _ hn
    · convert pos false true using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
    · convert neg true true using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
    · convert pos false false using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
    · convert neg true false using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring

theorem nonzero_ratios (k : ℕ) (n : Lattice) (hn : n≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ {z x : ℝ}, 0<z → z≤x → x≤4 →
      N (branch true k n x z) ≤ C*(z/x) ∧ N (branch false k n z x) ≤ C*(z/x) := by
  let L := radius k n
  have hL : 0<L := radius_pos k hn
  let C := scalarConst 1 L*Psize 1+scalarConst 2 L*Psize 2
  have hC : 0≤C := add_nonneg (mul_nonneg (scalarConst_pos 1 hL).le (ps_nonneg 1))
    (mul_nonneg (scalarConst_pos 2 hL).le (ps_nonneg 2))
  refine ⟨C+1,by linarith,?_⟩
  intro z x hz hzx hx4
  have h1 := block_ratios n hn 1 (Or.inl rfl) hL hz hzx hx4
  have h2 := block_ratios n hn 2 (Or.inr rfl) hL hz hzx hx4
  have H : scalarConst 1 L*(z/x)*Psize 1+scalarConst 2 L*(z/x)*Psize 2 ≤ (C+1)*(z/x) := by
    dsimp [C];nlinarith only [(div_pos hz (hz.trans_le hzx)).le]
  simp only [branch,if_neg hn]
  exact ⟨(N_add _ _).trans ((add_le_add h1.1 h2.1).trans H),(N_add _ _).trans ((add_le_add h1.2 h2.2).trans H)⟩

end Input3AllPeriod
