import Bound401
/-! Review 401 (review-owned, namespace KWHmu401R): mathematical controls at the exported chart-stage objects.
R1: the Cauchy hypothesis of the chart stage is live (compiled negation at the nonzero 272 witness).
R2: the chart limit of a constant sequence is the class's own field (identification, non-vacuous at vHq). -/
noncomputable section
open scoped Classical Topology
open Filter Set
set_option linter.unusedSectionVars false

namespace KWHmu401R
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387 KWHmu396 KWHmu401

/-- A point of the chart cube at height 1. -/
noncomputable def p1 : Point := fun i => if i = 3 then 1 else 0

theorem p1_mem (k : ℕ) : p1 ∈ Q0box k := by
  refine ⟨fun j => ?_, by simp [p1], by simp [p1]⟩
  have : p1 (Fin.castSucc j) = 0 := by
    simp only [p1]; rw [if_neg]; intro hj; have := congrArg Fin.val hj; simp at this; omega
  rw [this]; have := a_pos k; constructor <;> linarith

/-- The class-level field of the 272 witness at `p1` is the nonzero state `s0`. -/
theorem PhiF_vHq_p1 (k : ℕ) (mu : ℝ) : PhiF k mu (vHq k mu) p1 = s0 := by
  have e := T_vH k mu (p1_mem k)
  have hb1 : b1 1 = 1 := b1.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b1]))
  show (rS (p1 3)) ^ (-mu) • T268 k (vH k mu) p1 = s0
  rw [e]; simp [hy, p1, hb1]

/-- (R1, drop mutant for `hu`, compiled negation) without the Cauchy hypothesis the chart-stage
conclusion fails: the sequence `n • vHq` has no uniform (even pointwise) chart limit. -/
theorem R1_chart_needs_cauchy (k : ℕ) (mu : ℝ) :
    ¬ ∀ u : ℕ → HmuQ k mu, ∃ F : Point → St,
      TendstoUniformlyOn (fun n => PhiF k mu (u n)) F atTop (Q0box k) := by
  intro h
  obtain ⟨F, hF⟩ := h (fun n => (n : ℝ) • vHq k mu)
  have ht := hF.tendsto_at (p1_mem k)
  have hs := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  have hc : (fun n : ℕ => PhiF k mu ((((n + 1 : ℕ) : ℝ)) • vHq k mu) p1 - PhiF k mu ((n : ℝ) • vHq k mu) p1)
      = fun _ => s0 := by
    funext n
    rw [PhiF_sub, ← PhiF_vHq_p1 k mu]
    congr 1
    push_cast; rw [add_smul, one_smul]; abel
  have hs' : Tendsto (fun _ : ℕ => s0) atTop (𝓝 (F p1 - F p1)) := by
    rw [← hc]; exact hs
  rw [sub_self] at hs'
  exact s0_ne (tendsto_nhds_unique tendsto_const_nhds hs')

/-- (R2, identification) for a constant sequence every uniform chart limit is the class's own field. -/
theorem R2_const_limit {k : ℕ} {mu : ℝ} (x : HmuQ k mu) (F : Point → St)
    (hF : TendstoUniformlyOn (fun _ : ℕ => PhiF k mu x) F atTop (Q0box k)) :
    ∀ p ∈ Q0box k, F p = PhiF k mu x p :=
  fun p hp => tendsto_nhds_unique (hF.tendsto_at hp) tendsto_const_nhds

/-- (R2', non-vacuity at the exported package) the `F` of `chart_limit_full` for the constant
sequence `vHq` is nonzero at `p1`; so the packaged chart limit is not forced to vanish. -/
theorem R2_full_nonzero (k : ℕ) (mu : ℝ) :
    ∃ F : Point → St, TendstoUniformlyOn (fun _ : ℕ => PhiF k mu (vHq k mu)) F atTop (Q0box k) ∧
      DifferentiableOn ℝ F (Q0box k) ∧ F p1 = s0 ∧ F p1 ≠ 0 := by
  obtain ⟨F, hF, hd, -⟩ := chart_limit_full (fun _ : ℕ => vHq k mu) (cauchySeq_const (vHq k mu))
  have e : F p1 = s0 := (R2_const_limit _ F hF p1 (p1_mem k)).trans (PhiF_vHq_p1 k mu)
  exact ⟨F, hF, hd, e, e ▸ s0_ne⟩

end KWHmu401R
