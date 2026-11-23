import Input3HorizontalScale
import Input3AllHeightEnvelope

open scoped BigOperators
open Input3SeparatedKernel Input3LatticeShells Input3FrequencyCutoff Input3HorizontalScale
open Input3ComparableSymbol GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalKernel

noncomputable def cutoff (L : ℝ) (j : Fin 3) (n : Lattice) : ℝ := box L j (fun k => (n k:ℝ))
noncomputable def low (L : ℝ) (j : Fin 3) (i : Fin 5) (y s : ℝ) (p q : Fin 24)
    (n : Lattice) : ℂ := cutoff L j n • coeff i y s n p q
noncomputable def high (L : ℝ) (j : Fin 3) (i : Fin 5) (y s : ℝ) (p q : Fin 24)
    (n : Lattice) : ℂ := (1-cutoff L j n) • coeff i y s n p q

theorem split (L : ℝ) (j : Fin 3) (i : Fin 5) (y s : ℝ) (p q : Fin 24) :
    (fun n => coeff i y s n p q) = low L j i y s p q + high L j i y s p q := by
  funext n
  change _ = cutoff L j n • coeff i y s n p q + (1-cutoff L j n) • coeff i y s n p q
  rw [← add_smul,add_sub_cancel,one_smul]

theorem cutoff_shell {L : ℝ} (hL : 0<L) {j : Fin 3} {n : Lattice} (hc : cutoff L j n ≠ 0) :
    (shell n:ℝ) ≤ 6*L := by
  have h := box_support hL j (fun k => (n k:ℝ)) hc
  rw [shell_real,Fin.sum_univ_three]; linarith [h 0,h 1,h 2]

theorem radius_low {L : ℝ} (hL : 0<L) {j : Fin 3} {n : Lattice} (hc : cutoff L j n ≠ 0) :
    lam n ≤ 8*L := by
  have h := box_support hL j (fun k => (n k:ℝ)) hc
  have hp : Real.pi/3 ≤ 2 := by linarith [Real.pi_lt_four]
  have hcoord k : |xi n k| ≤ 4*L := by
    rw [GmLatticeGuard244.abs_xi244]
    have hb := mul_le_mul hp (h k) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [Fin.sum_univ_three]
  have hs (k : Fin 3) : (xi n k)^2 ≤ (4*L)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
  nlinarith only [hs 0,hs 1,hs 2,sq_nonneg L]

theorem mass_low : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 32 ≤ L → ∀ (j : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → 1 ≤ max y s*(L:ℝ) → ∀ (p q : Fin 24),
    Summable (fun n => ‖low L j i y s p q n‖) ∧
    ∑' n, ‖low L j i y s p q n‖ ≤ C*factor i (max y s) L*(L:ℝ)^3 := by
  obtain ⟨A,hA,hv⟩ := Input3UniformNearSymbol.value_envelope
  obtain ⟨B,hB,hr⟩ := Input3UniformNearSymbol.rows
  let D := 9*(A+B)
  refine ⟨8*343*D,by dsimp [D]; positivity,?_⟩
  intro L hL j i y s hy hy4 hs hs4 hscale p q
  have hl : (32:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  let M := max y s
  have hM : 0 < M := hy.trans_le (le_max_left ..)
  have hfac : 0 < factor i M L := by unfold factor; split <;> positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have zero_of (n : Lattice) (hc : cutoff L j n=0) : low L j i y s p q n = 0 := by simp [low,hc]
  have hb (n : Lattice) : ‖low L j i y s p q n‖ ≤ D*factor i M L := by
    by_cases hc : cutoff L j n = 0
    · rw [zero_of n hc,norm_zero]; positivity
    have hcut : 0 ≤ cutoff L j n ∧ cutoff L j n ≤ 1 := box_mem L j (fun k => (n k:ℝ))
    have hentry : ‖low L j i y s p q n‖ ≤ N (coeff i y s n) := by
      rw [low,norm_smul,Real.norm_eq_abs,abs_of_nonneg hcut.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hcut.2).trans (Input3UniformModes.entry_le _ _ _)
    have he : Real.exp (-|y-s| *lam n) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (Real.sqrt_nonneg _))
    by_cases hi : i=0
    · subst i
      rw [factor,if_pos rfl,mul_one]
      have hv' : N (coeff 0 y s n) ≤ A*Real.exp (-|y-s| *lam n) := hv y s hy hy4 hs hs4 n
      apply hentry.trans (hv'.trans _)
      dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left he hA.le]
    · rw [factor,if_neg hi]
      have hu := radius_low hL0 hc
      have hnm := mul_le_mul hu (le_max_left y s) hy.le (by positivity : 0 ≤ 8*(L:ℝ))
      have hh : 1+lam n*y ≤ 9*(M*(L:ℝ)) := by change 1 ≤ M*L at hscale; dsimp [M] at *; nlinarith only [hnm,hscale]
      apply hentry.trans ((hr _ _ _ hy hy4 hs hs4 n).trans _)
      calc
        _ ≤ B*(1+lam n*y) := mul_le_of_le_one_right (by have := Real.sqrt_nonneg (∑ j, (xi n j)^2); change 0 ≤ lam n at this; positivity) he
        _ ≤ B*(9*(M*L)) := mul_le_mul_of_nonneg_left hh hB.le
        _ ≤ _ := by dsimp only [D]; nlinarith only [mul_nonneg hA.le (mul_nonneg hM.le hL0.le)]
  have hzero (n : Lattice) (hz : 6*L < shell n) : ‖low L j i y s p q n‖=0 := by
    apply norm_eq_zero.mpr; apply zero_of
    by_contra hc
    have hn := cutoff_shell hL0 hc
    exact (not_lt_of_ge hn) (by exact_mod_cast hz)
  obtain ⟨hS,hT⟩ := Input3ScaledLattice.low_mass (mul_nonneg hD.le hfac.le) (6*L)
    (fun n => ‖low L j i y s p q n‖) (fun n => norm_nonneg _) hb hzero
  refine ⟨hS,hT.trans ?_⟩
  push_cast
  have hle : 6*(L:ℝ)+1 ≤ 7*L := by linarith
  have hcube := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 6*L+1) hle 3
  have hmain := mul_le_mul_of_nonneg_left hcube (show 0 ≤ 8*(D*factor i M L) by positivity)
  change _ ≤ 8*343*D*factor i M L*(L:ℝ)^3
  linarith only [hmain]

end Input3HorizontalKernel
