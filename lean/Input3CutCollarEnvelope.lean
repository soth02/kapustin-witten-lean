import Input3CutEnergyPropagation
import Input3UniformCollarSums
open Set Filter GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3AllPeriod
open Input3CollarBlocks Input3CollarMatrix Input3CorrectedColumns
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

private theorem high_block (n : Lattice) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2)
    {L y : ℝ} (hL : 1≤L) (hy : 0<y) (hy1 : y≤1) :
    N (assemble n a (columns false L a y 3)) ≤
      11*(y/3)*(1+L*3)^2*Real.exp (-(L*3)/2)*Psize a := by
  have pos (p q) := Input3UniformCollarBlocks.scalar p q a ha 3 y L hy (by linarith) (by norm_num) hL
  have neg (p q) : |(-((V p a (L*3)-R p a (L*3)*qa a L)*R q a (L*y)))| ≤
      11*(y/3)*(1+L*3)^2*Real.exp (-(L*3)/2) := by
    simpa only [abs_neg] using pos p q
  apply b_bound _ hn
  · convert pos false true using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
  · convert neg true true using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
  · convert pos false false using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring
  · convert neg true false using 2; dsimp [columns,outer,sourceCovector,regular,decaying,R,V]; ring

def highConst : ℝ := 11/3*(Psize 1+Psize 2)*Input3UniformCollarRow.K

theorem high_smoothing {k : ℕ} {n : Lattice} (hn : n≠0) (hL : 1≤radius k n)
    {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    N (branch false k n y 3) ≤ y*(highConst*Real.exp (-3*radius k n/4)) := by
  let L := radius k n
  let P := Psize 1+Psize 2
  have hP : 0≤P := add_nonneg (ps_nonneg _) (ps_nonneg _)
  have h0 : 0≤L := (radius_pos k hn).le
  let U := L*3
  have hU : 0≤U := mul_nonneg h0 (by norm_num)
  have hb := add_le_add (high_block n hn 1 (Or.inl rfl) hL hy hy1) (high_block n hn 2 (Or.inr rfl) hL hy hy1)
  rw [branch,if_neg hn]
  apply (N_add _ _).trans (hb.trans _)
  calc
    _ = (y*(11/3)*P)*((1+U)^2*Real.exp (-U/2)) := by dsimp [P,U,L];ring
    _ ≤ (y*(11/3)*P)*(Input3UniformCollarRow.K*Real.exp (-U/4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (Input3UniformCollarRow.absorb U hU)
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg (1+U)) hU]) (Real.exp_pos _).le
    _ = _ := by dsimp [P,U,L,highConst];rw [show -(radius k n*3)/4 = -3*radius k n/4 by ring];ring

private theorem zero_terms {y : ℝ} (hy : 0<y) (hy1 : y≤1) (A B : M24) :
    N (((y/3:ℝ):ℂ) • A + (((y/3)^2:ℝ):ℂ) • B) ≤ y*((N A+N B)/3) := by
  apply (N_add _ _).trans
  simp only [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤y/3 by positivity),
    abs_of_nonneg (sq_nonneg (y/3))]
  nlinarith only [mul_le_mul_of_nonneg_right (show (y/3)^2≤y/3 by nlinarith [mul_nonneg hy.le (show 0≤3-y by linarith)]) (N_nonneg B)]

private theorem individual (k : ℕ) (n : Lattice) : ∃ C : ℝ, ∀ {y : ℝ}, 0<y → y≤1 →
    N (branch false k n y 3) ≤ y*C := by
  by_cases hn : n=0
  · subst n
    use (N (Ec 1)+N (Ec 2))/3
    intro y hy hy1
    rw [show branch false k 0 y 3=kMinus 0 y 3 by rw [branch,if_pos rfl]; rfl,
      kMinus_zero,GmZeroMode212.N_neg]
    exact zero_terms hy hy1 (Ec 1) (Ec 2)
  · obtain ⟨D,_,hD⟩ := nonzero_ratios k n hn
    exact ⟨D/3, fun hy hy1 => (hD hy (by linarith) (by norm_num)).2.trans_eq (by ring)⟩

private theorem exp_sum (k : ℕ) (b : ℝ) (hb : 0<b) :
    Summable (fun n : Lattice => Real.exp (-b*radius k n)) := by
  obtain ⟨D,hD,S⟩ := Input3UniformCollarSums.mass
  let m := min (4:ℝ) (4*b*scale k)
  have hm : 0<m := lt_min (by norm_num) (by have := scale_pos k; positivity)
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ (S m hm (min_le_left ..)).1
  intro n
  apply Real.exp_le_exp.mpr
  dsimp [radius]
  nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (4:ℝ) (4*b*scale k)) (show 0≤lam n from Real.sqrt_nonneg _)]

/-- A common lower-collar majorant for every derivative order at every fixed period.
The finitely many low frequencies, including zero, use their actual branches. -/
theorem smoothing (k : ℕ) : ∃ H : Lattice → ℝ, (∀ n, 0≤H n) ∧
    (∀ m : ℕ, Summable (fun n => (1+radius k n)^m*H n)) ∧
    ∀ n {y : ℝ}, 0<y → y≤1 → N (branch false k n y 3) ≤ y*H n := by
  classical
  choose D hD using individual k
  let H (n : Lattice) := if 1≤radius k n ∧ n≠0 then highConst*Real.exp (-3*radius k n/4) else max 0 (D n)
  have hi : ∀ᶠ n : Lattice in cofinite, 1≤radius k n ∧ n≠0 := by
    have h := (exp_sum k 1 zero_lt_one).tendsto_cofinite_zero.eventually_le_const (Real.exp_pos (-1))
    filter_upwards [h, (show ∀ᶠ n : Lattice in cofinite, n≠0 by simpa only [Filter.eventually_cofinite,not_not,Set.setOf_eq_eq_singleton] using Set.finite_singleton (0:Lattice))] with n hn hz
    exact ⟨by have := Real.exp_le_exp.mp hn;linarith,hz⟩
  have hC : 0≤highConst := by
    have hP := add_nonneg (ps_nonneg 1) (ps_nonneg 2)
    dsimp [highConst,Input3UniformCollarRow.K];positivity
  refine ⟨H,fun n => by dsimp [H];split_ifs <;> positivity,?_,?_⟩
  · intro m
    let B := highConst*((m.factorial:ℝ)*4^m*Real.exp (1/4))
    have hsum := (exp_sum k (1/2) (by norm_num)).mul_left B
    have envelope : Summable (fun n => (1+radius k n)^m*(highConst*Real.exp (-3*radius k n/4))) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
      · have hr : 0≤radius k n := mul_nonneg (scale_pos k).le (Real.sqrt_nonneg _)
        positivity
      · let L := radius k n
        have hL : 0≤L := mul_nonneg (scale_pos k).le (Real.sqrt_nonneg _)
        have hf := Real.pow_div_factorial_le_exp ((1+L)/4) (by positivity) m
        have hp : (1+L)^m ≤ ((m.factorial:ℝ)*4^m)*Real.exp ((1+L)/4) := by
          rw [div_pow,div_div,div_le_iff₀ (by positivity)] at hf
          nlinarith only [hf]
        apply (mul_le_mul_of_nonneg_right hp (mul_nonneg hC (Real.exp_pos _).le)).trans_eq
        change _ = B*Real.exp (-(1/2)*L)
        dsimp [B]
        rw [show (1+L)/4=1/4+L/4 by ring,Real.exp_add]
        rw [show Real.exp (-3*radius k n/4)=Real.exp (-3*L/4) from rfl,
          show -(1/2)*L=L/4+-3*L/4 by ring,Real.exp_add]
        ring
    exact envelope.congr_cofinite (hi.mono fun n hn => by simp [H,hn])
  · intro n y hy hy1
    dsimp [H]
    split_ifs with hn
    · exact high_smoothing hn.2 hn.1 hy hy1
    · exact (hD n hy hy1).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hy.le)

end Input3CutEnergy
