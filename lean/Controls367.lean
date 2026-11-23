import Xbar367
/-! Job 367 controls. First test: the weighted seminorm is nonzero on the accepted witness
`KWMW272X.wX` (Nonvac272.lean:11, `wX_in_XlamS` :59). C2: satisfiability witnesses for `XS` and `XlamBar`
(nonzero elements) and the refuting element `uB` (a nonzero boundary-supported field in `XlamS` with
seminorm 0), which shows the seminorm is not a norm on `XlamS` and that `embXS` is not injective;
the completion's Hausdorff quotient kills exactly such elements. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace KWMW367C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW343 KWMW367 KWMW272X

/-- The witness as an element of `XS`. -/
def wXS (k : ℕ) (lam : ℝ) : XS k lam := (⟨wX k, wX_in_XlamS k lam⟩ : ↥(XlamSSub k lam))

theorem wI_wX_ne_zero (k : ℕ) (lam : ℝ) : wI k lam (wX k) ≠ 0 := by
  intro h0
  rw [wI, lintegral_eq_zero_iff' (weightedDensity_aemeas lam (wX_in_XlamS k lam).2.1),
    Filter.EventuallyEq, ae_restrict_iff' (Q0box_meas k)] at h0
  set U : Set Point := Q0box k ∩ {p : Point | 1 - 1/20 < p 3 ∧ p 3 < 1 + 1/20} with hU
  have hUo : IsOpen U :=
    (Q0box_open k).inter ((isOpen_lt continuous_const (continuous_apply 3)).inter
      (isOpen_lt (continuous_apply 3) continuous_const))
  have hUne : U.Nonempty := by
    refine ⟨fun i => if i = 3 then 1 else 0, ?_, ?_⟩
    · have ha := a_pos k
      refine ⟨fun j => ?_, by simp, by simp⟩
      have hj : (Fin.castSucc j : Fin 4) ≠ 3 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [hj, if_false]; constructor <;> linarith
    · simp only [if_true, Set.mem_setOf_eq]; constructor <;> norm_num
  have hpos := hUo.measure_pos volume hUne
  have hnull : volume U = 0 := by
    rw [measure_zero_iff_ae_nmem]
    refine h0.mono fun p hp hpU => ?_
    have hq := hpU.1
    have h1 := hp hq
    have hy3 : 0 < p 3 := hq.2.1
    have hr : 0 < rS (p 3) := rS_pos hq.2.1 hq.2.2
    have hb : b1 (p 3) = 1 := by
      refine b1.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have hri : b1.rIn = 1/20 := rfl
      rw [hri]; constructor <;> linarith [hpU.2.1, hpU.2.2]
    have hJ : 0 < Jy (p 3) := by
      have hs : 0 < ‖s0‖ ^ 2 := pow_pos (norm_pos_iff.2 s0_ne) 2
      have hn : ‖hy (p 3)‖ ^ 2 = ‖s0‖ ^ 2 := by
        show ‖b1 (p 3) • s0‖ ^ 2 = _
        rw [hb, one_smul]
      unfold Jy; rw [hn]
      have : 0 ≤ ∑ axis : Fin 4, ‖kprof axis (p 3)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have hw : 0 < weightedDensity lam (T268 k (wX k)) p := by
      unfold weightedDensity; rw [jet_eq k hq]
      exact mul_pos (Real.rpow_pos_of_pos hr _) hJ
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
    linarith
  exact (ne_of_gt hpos) hnull

/-- First test: the seminorm is definite on the accepted nonzero witness. -/
theorem wN_wX_pos (k : ℕ) (lam : ℝ) : 0 < wN k lam (wX k) := by
  have hne := wI_wX_ne_zero k lam
  have htop := (wI_lt_top (wX_in_XlamS k lam)).ne
  unfold wN
  exact ENNReal.toReal_pos (by
      intro h; rw [ENNReal.rpow_eq_zero_iff] at h
      rcases h with h | h
      · exact hne h.1
      · exact htop h.1)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop)

/-- C2 satisfiability: nonzero elements of `XS` and of `XlamBar`, every `k`, `lam`. -/
theorem XS_nonzero (k : ℕ) (lam : ℝ) : wXS k lam ≠ 0 := by
  intro h
  have h' : ‖wXS k lam‖ = 0 := by rw [h, norm_zero]
  rw [norm_XS] at h'
  exact (ne_of_gt (wN_wX_pos k lam)) h'

theorem XlamBar_nonzero (k : ℕ) (lam : ℝ) : embXS k lam (wXS k lam) ≠ 0 := by
  intro h
  have h' := norm_embXS (wXS k lam)
  rw [h, norm_zero] at h'
  exact (ne_of_gt (wN_wX_pos k lam)) h'.symm

/-! ## C2 refuting element: a nonzero `XlamS` field of seminorm zero (boundary-supported). -/

/-- `uB = s0` on the boundary face `y = 0`, zero elsewhere. -/
def uB (k : ℕ) : MState k := fun m => if (m.2 : ℝ) = 0 then s0 else 0

theorem T_uB (k : ℕ) : T268 k (uB k) = T268 k 0 := by
  rw [map_zero]; funext p
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hp
  · have : (proj k p (Q0box_y hp)).2.1 ≠ 0 := ne_of_gt hp.2.1
    simp [uB, this]
  · rfl

theorem uB_mem (k : ℕ) (lam : ℝ) : uB k ∈ XlamS k lam := by
  have h0 := XlamS_zero k lam
  refine ⟨?_, ?_, ?_⟩
  · refine (differentiableOn_const (0 : KWA1BackgroundInteraction.State)).congr fun q hq => ?_
    have hq3 : q 3 ∈ Icc (0:ℝ) 4 := ⟨hq.1.le, hq.2.le⟩
    have : (proj k q hq3).2.1 ≠ 0 := ne_of_gt hq.1
    simp [lift, hq3, uB, this]
  · rw [T_uB]; exact h0.2.1
  · rw [T_uB]; exact h0.2.2

theorem uB_ne_zero (k : ℕ) : uB k ≠ 0 := by
  intro h
  have e := congrFun h ((fun _ => 0), ⟨0, by norm_num, by norm_num⟩)
  simp [uB] at e
  exact s0_ne e

theorem wN_uB (k : ℕ) (lam : ℝ) : wN k lam (uB k) = 0 := by
  have h1 : wN k lam (uB k) = wN k lam 0 := by unfold wN wI; rw [T_uB]
  rw [h1]
  have := wN_smul (k := k) (lam := lam) 0 (XlamS_zero k lam)
  simpa using this

/-- Refutation of definiteness on `XlamS` (kernel named: `uB`). -/
theorem not_definite (k : ℕ) (lam : ℝ) : ∃ u ∈ XlamS k lam, u ≠ 0 ∧ wN k lam u = 0 :=
  ⟨uB k, uB_mem k lam, uB_ne_zero k, wN_uB k lam⟩

/-- Refutation of injectivity of `XS → XlamBar`: `uB` embeds to `0` (quotient is real). -/
theorem embXS_not_injective (k : ℕ) (lam : ℝ) : ¬ Function.Injective (embXS k lam) := by
  intro hinj
  let v : XS k lam := (⟨uB k, uB_mem k lam⟩ : ↥(XlamSSub k lam))
  have hv : embXS k lam v = 0 := by
    rw [← norm_eq_zero, norm_embXS]; exact wN_uB k lam
  have : v = 0 := hinj (by rw [hv, map_zero])
  have hval : (v : ↥(XlamSSub k lam)).1 = 0 := by rw [this]; rfl
  exact uB_ne_zero k hval

end KWMW367C
