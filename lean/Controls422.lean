import SeamOff422
/-! Job 422 controls. C1: dropping derivative matching across the seam is refuted by a compiled |x|-type
counter-family (the vee `glue 0 (-x) x`), for both the matching form (b) and the off-seam form (b+).
Each witness satisfies every other hypothesis of its lemma; only the dropped clause fails. -/
noncomputable section
open Set Filter Topology

namespace KWSeam422
namespace Controls

/-- The vee `|x|` written as a glued function. -/
def vee : ℝ → ℝ := glue 0 (fun x => -x) (fun x => x)

theorem vee_not_diff : ¬ DifferentiableAt ℝ vee 0 := by
  intro h
  have hd := h.hasDerivAt
  have h1 : HasDerivWithinAt vee (-1) (Iic 0) 0 :=
    ((hasDerivAt_id (0:ℝ)).neg).hasDerivWithinAt.congr
      (fun x hx => by simp [vee, glue, show x ≤ 0 from hx]) (by simp [vee, glue])
  have h2 : HasDerivWithinAt vee 1 (Ici 0) 0 := by
    refine (hasDerivAt_id (0:ℝ)).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [vee, glue])
    simp only [vee, glue, id]
    split_ifs with hx0
    · have : x = 0 := le_antisymm hx0 hx
      simp [this]
    · rfl
  have e1 := (uniqueDiffOn_Iic (0:ℝ) 0 right_mem_Iic).eq_deriv _ hd.hasDerivWithinAt h1
  have e2 := (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici).eq_deriv _ hd.hasDerivWithinAt h2
  linarith

/-- Mutant of `seam_limit_1d` on `(-1,1)`, seam `0`, with ONLY the derivative-matching clause `hder` dropped. -/
def MutNoMatch : Prop :=
  ∀ (uL uR uL' uR' : ℕ → ℝ → ℝ) (gL gR gL' gR' : ℝ → ℝ),
    (∀ n, ∀ x ∈ Ioo (-1:ℝ) 0, HasDerivAt (uL n) (uL' n x) x) →
    (∀ n, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (uR n) (uR' n x) x) →
    (∀ n, HasDerivWithinAt (uL n) (uL' n 0) (Iic 0) 0) →
    (∀ n, HasDerivWithinAt (uR n) (uR' n 0) (Ici 0) 0) →
    (∀ n, uL n 0 = uR n 0) →
    (∀ x ∈ Ioc (-1:ℝ) 0, Tendsto (fun n => uL n x) atTop (𝓝 (gL x))) →
    (∀ x ∈ Ico (0:ℝ) 1, Tendsto (fun n => uR n x) atTop (𝓝 (gR x))) →
    TendstoUniformlyOn uL' gL' atTop (Ioc (-1) 0) →
    TendstoUniformlyOn uR' gR' atTop (Ico 0 1) →
    ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (glue 0 gL gR) (glue 0 gL' gR' x) x

theorem const_unif {S : Set ℝ} (c : ℝ → ℝ) :
    TendstoUniformlyOn (fun (_ : ℕ) => c) c atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun n x _ => by simpa using hε

/-- **C1 (matching form)**: the mutant is false; witness the constant vee family (derivatives -1 | 1). -/
theorem C1_drop_match : ¬ MutNoMatch := by
  intro H
  have := H (fun _ x => -x) (fun _ x => x) (fun _ _ => -1) (fun _ _ => 1)
    (fun x => -x) (fun x => x) (fun _ => -1) (fun _ => 1)
    (fun _ x _ => (hasDerivAt_id x).neg) (fun _ x _ => hasDerivAt_id x)
    (fun _ => ((hasDerivAt_id (0:ℝ)).neg).hasDerivWithinAt) (fun _ => (hasDerivAt_id (0:ℝ)).hasDerivWithinAt)
    (fun _ => by simp) (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
    (const_unif _) (const_unif _) 0 ⟨by norm_num, by norm_num⟩
  exact vee_not_diff this.differentiableAt

/-- Mutant of `seam_limit_offseam` on `(-1,1)`, seam `0`, with differentiability AT the seam dropped
(each `f n` differentiable only off the seam). -/
def MutNoSeamDiff : Prop :=
  ∀ (f f' : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ n, ∀ x ∈ Ioo (-1:ℝ) 1, x ≠ 0 → HasDerivAt (f n) (f' n x) x) →
    UniformCauchySeqOn f' atTop (Ioo (-1:ℝ) 1 \ {0}) →
    (∀ x ∈ Ioo (-1:ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∃ g' : ℝ → ℝ, TendstoUniformlyOn f' g' atTop (Ioo (-1) 1) ∧ ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt g (g' x) x

/-- **C1 (off-seam form)**: the mutant is false; the constant vee family has derivatives `-1 | 1` off the seam. -/
theorem C1_drop_seam_diff : ¬ MutNoSeamDiff := by
  intro H
  have hd : ∀ n : ℕ, ∀ x ∈ Ioo (-1:ℝ) 1, x ≠ 0 →
      HasDerivAt ((fun (_ : ℕ) => vee) n) ((fun (_ : ℕ) => glue 0 (fun _ => -1) (fun _ => 1)) n x) x := by
    intro n x _ hx0
    rcases lt_or_gt_of_ne hx0 with h | h
    · have e : glue 0 (fun _ => (-1:ℝ)) (fun _ => 1) x = -1 := by simp [glue, le_of_lt h]
      simp only [e]; exact glue_hasDerivAt_left h (hasDerivAt_id x).neg
    · have e : glue 0 (fun _ => (-1:ℝ)) (fun _ => 1) x = 1 := by simp [glue, not_le.mpr h]
      simp only [e]; exact glue_hasDerivAt_right h (hasDerivAt_id x)
  have hc : UniformCauchySeqOn (fun (_ : ℕ) => glue 0 (fun _ => (-1:ℝ)) (fun _ => 1)) atTop
      (Ioo (-1:ℝ) 1 \ {0}) := (const_unif _).uniformCauchySeqOn
  obtain ⟨g', -, hg⟩ := H _ _ vee hd hc (fun _ _ => tendsto_const_nhds)
  exact vee_not_diff (hg 0 ⟨by norm_num, by norm_num⟩).differentiableAt

end Controls
end KWSeam422
