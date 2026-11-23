import Input3ScaledLatticeMass

open scoped Topology
open Set Filter Input3SeparatedKernel Input3LatticeShells
set_option autoImplicit false
noncomputable section
namespace Input3FrequencyCutoff

noncomputable def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

theorem flat_in {x : ℝ} (hx : |x| ≤ 1) : bump x = 1 :=
  bump.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hx)

theorem flat_out {x : ℝ} (hx : 2 ≤ |x|) : bump x = 0 :=
  bump.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero] using hx)

theorem jet_bounded (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, |iteratedDeriv m (⇑bump) x| ≤ D := by
  have hc : Continuous (iteratedDeriv m (⇑bump)) := (bump.contDiff (n:=m)).continuous_iteratedDeriv m le_rfl
  have hs (a : ℕ) : HasCompactSupport (iteratedDeriv a (⇑bump)) := by
    induction a with
    | zero => simpa only [iteratedDeriv_zero] using bump.hasCompactSupport
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨D,hD⟩ := (hs m).exists_bound_of_continuous hc
  exact ⟨D,(abs_nonneg _).trans (hD 0),hD⟩

noncomputable def scaled (L : ℝ) (x : ℝ) := bump (L⁻¹*x)

theorem scaled_jet (m : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, |iteratedDeriv m (scaled L) x| ≤ D*L⁻¹^m := by
  obtain ⟨D,hD,hm⟩ := jet_bounded m
  refine ⟨D,hD,fun x => ?_⟩
  unfold scaled
  rw [iteratedDeriv_comp_const_mul (bump.contDiff (n:=m)),abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) _),mul_comm D]
  exact mul_le_mul_of_nonneg_left (hm _) (pow_nonneg (inv_nonneg.mpr hL.le) _)

/-- Perpendicular coordinates enter only as an indicator. Along the summation-by-parts
axis the multiplier is smooth and has a full plateau around low frequencies. -/
noncomputable def box (L : ℝ) (j : Fin 3) (ξ : Fin 3 → ℝ) : ℝ :=
  if ∀ k, k≠j → |ξ k| ≤ L then scaled L (ξ j) else 0

theorem box_mem (L : ℝ) (j : Fin 3) (ξ : Fin 3 → ℝ) : 0 ≤ box L j ξ ∧ box L j ξ ≤ 1 := by
  unfold box
  split
  · exact ⟨bump.nonneg,bump.le_one⟩
  · norm_num

theorem box_one {L : ℝ} (hL : 0 < L) (j : Fin 3) (ξ : Fin 3 → ℝ)
    (h : ∀ k, |ξ k| ≤ L) : box L j ξ = 1 := by
  rw [box,if_pos (fun k _ => h k)]
  apply flat_in
  rw [abs_mul,abs_of_pos (inv_pos.mpr hL)]
  exact (inv_mul_le_iff₀ hL).mpr (by simpa using h j)

theorem box_support {L : ℝ} (hL : 0 < L) (j : Fin 3) (ξ : Fin 3 → ℝ)
    (hn : box L j ξ ≠ 0) : ∀ k, |ξ k| ≤ 2*L := by
  by_cases ht : ∀ k, k≠j → |ξ k| ≤ L
  · intro k
    by_cases he : k=j
    · subst k
      apply le_of_lt
      by_contra! hj
      apply hn
      rw [box,if_pos ht]
      apply flat_out
      rw [abs_mul,abs_of_pos (inv_pos.mpr hL)]
      exact (le_inv_mul_iff₀ hL).mpr (by linarith)
    · exact (ht k he).trans (by linarith)
  · exact False.elim (hn (by simp [box,ht]))

end Input3FrequencyCutoff
