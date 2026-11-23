import Input3CosinePolynomials

open Set Metric 
open Input3FiniteChart (Space)
open Input3OriginalProjectors (Label cell)
open MWLitSpModeContract784 (xi)
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

def peak (r : Space) : ℝ := (3+∑ j : Fin 3, Real.cos ((Real.pi/3)*r j))/6

theorem peak_cont : Continuous peak := (continuous_const.add (continuous_finset_sum _
  (fun i _ => Real.continuous_cos.comp (continuous_const.mul (continuous_apply i))))).div_const _

theorem peak_zero : peak 0=1 := by norm_num [peak,Fin.sum_univ_three]

theorem peak_nonneg (r : Space) : 0≤peak r := by
  dsimp only [peak]
  rw [Fin.sum_univ_three]
  linarith only [Real.neg_one_le_cos ((Real.pi/3)*r 0), Real.neg_one_le_cos ((Real.pi/3)*r 1),
    Real.neg_one_le_cos ((Real.pi/3)*r 2)]

theorem peak_le (r : Space) : peak r≤1 := by
  dsimp only [peak]
  rw [Fin.sum_univ_three]
  linarith only [Real.cos_le_one ((Real.pi/3)*r 0), Real.cos_le_one ((Real.pi/3)*r 1),
    Real.cos_le_one ((Real.pi/3)*r 2)]

theorem peak_periodic (r : Space) (j : Fin 3) : peak (r+Pi.single j 6)=peak r := by
  unfold peak
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=j
  · subst i
    simp only [Pi.add_apply,Pi.single_eq_same]
    rw [show (Real.pi/3)*(r j+6)=(Real.pi/3)*r j+2*Real.pi by ring,Real.cos_add_two_pi]
  · simp [Pi.single_eq_of_ne hi]

theorem peak_even (r : Space) : peak (-r)=peak r := by simp [peak]

theorem peak_poly : peak∈polys := by
  have w (j : Fin 3) (x : Space) : wave (Pi.single j 1) x = Real.cos ((Real.pi/3)*x j) := by
    unfold wave angle xi
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have heq : peak = (1/6:ℝ) • ((3:ℝ) • (1:Space → ℝ) + ∑ j : Fin 3,wave (Pi.single j 1)) := by
    funext x; simp only [peak,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,Pi.one_apply,smul_eq_mul,w]; ring
  rw [heq]
  exact polys.smul_mem _ (polys.add_mem (polys.smul_mem _ polys_one) (Submodule.sum_mem _ (fun j _ => wave_mem _)))

theorem peak_unique {r : Space} (h : r∈closedBall (0:Space) 3) (hp : peak r=1) : r=0 := by
  have hdist : ‖r‖≤3 := by simpa only [mem_closedBall,dist_zero_right] using h
  have hc (j : Fin 3) : Real.cos ((Real.pi/3)*r j)=1 := by
    have hh : ∑ i : Fin 3, (1-Real.cos ((Real.pi/3)*r i))=0 := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] 
      unfold peak at hp; linarith
    have hj := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : Fin 3 => 1-Real.cos ((Real.pi/3)*r i))
      (fun i _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ j)
    linarith [Real.cos_le_one ((Real.pi/3)*r j)]
  funext j
  have hb : |r j|≤3 := (norm_le_pi_norm r j).trans hdist
  have hx : |(Real.pi/3)*r j|≤Real.pi := by
    rw [abs_mul,abs_of_pos (by positivity : 0<Real.pi/3)]
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0≤Real.pi/3)]
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_le.mp hx).1,Real.pi_pos])
    (by linarith [(abs_le.mp hx).2,Real.pi_pos])).mp (hc j)
  exact (mul_eq_zero.mp h0).resolve_left (by positivity)

theorem outside {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℝ, 0≤a ∧ a<1 ∧ ∀ r∈cell, ε≤‖r‖ → peak r≤a := by
  let S := closedBall (0:Space) 3 \ ball 0 ε
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have sub {r : Space} (hr : r∈cell) (h : ε≤‖r‖) : r∈S := by
    constructor
    · rw [mem_closedBall,dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤3)).mpr (fun j => ?_)
      exact (abs_lt.mpr (hr j)).le
    · simpa only [mem_ball,dist_zero_right,not_lt] using h
  by_cases hn : S.Nonempty
  · obtain ⟨r,hr,hmax⟩ := hs.exists_isMaxOn hn peak_cont.continuousOn
    refine ⟨peak r,peak_nonneg _,lt_of_le_of_ne (peak_le _) (fun hz => ?_),fun z hz h => hmax (sub hz h)⟩
    have he := peak_unique hr.1 hz
    exact hr.2 (he ▸ mem_ball_self hε)
  · exact ⟨0,le_rfl,zero_lt_one,fun r hr h => (hn ⟨r,sub hr h⟩).elim⟩

end Input3PositiveApprox
