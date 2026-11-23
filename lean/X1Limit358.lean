import FprimeCore255

/-! X1 at the literal 255 sets. Point and St retain their imported maximum metrics.
No quotient, derivative, trace, periodicity or completeness premise is introduced. -/
noncomputable section
set_option autoImplicit false

namespace KWXprimeX1358
open Set Filter
open scoped Topology BigOperators
open KWTargetPerturbation KWFmu370 KWMW268 KWFprime255

/-- A fixed limit value test has input tests converging to it. -/
theorem lift_V {a : ℕ → Point → St} {b : Point → St}
    (hl : ∀ p, p ∈ Q0box 0 → Tendsto (fun n => a n p) atTop (𝓝 (b p)))
    {r : ℝ} (hr : r ∈ VSet b) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ VSet (a n)) ∧ Tendsto v atTop (𝓝 r) := by
  rcases hr with rfl | ⟨p, hp, rfl⟩
  · exact ⟨fun _ => 0, fun _ => Set.mem_insert _ _, tendsto_const_nhds⟩
  · exact ⟨fun n => ‖a n p‖,
      fun n => Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩, (hl p hp).norm⟩

/-- A fixed pair test keeps the same points, distance, height and exponent. -/
theorem lift_H {a : ℕ → Point → St} {b : Point → St}
    (hl : ∀ p, p ∈ Q0box 0 → Tendsto (fun n => a n p) atTop (𝓝 (b p)))
    {r : ℝ} (hr : r ∈ HSet b) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ HSet (a n)) ∧ Tendsto v atTop (𝓝 r) := by
  rcases hr with rfl | ⟨p, hp, q, hq, hd0, hd, rfl⟩
  · exact ⟨fun _ => 0, fun _ => Set.mem_insert _ _, tendsto_const_nhds⟩
  · have hden : 0 < (dist p q / p 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hd0 (pos3 hp)) _
    exact ⟨fun n => ‖a n p - a n q‖ / (dist p q / p 3) ^ (1 / 3 : ℝ),
      fun n => Set.mem_insert_of_mem _ ⟨p, hp, q, hq, hd0, hd, rfl⟩,
      ((hl p hp).sub (hl q hq)).norm.div_const _⟩

theorem NN_nonneg_raw {f : Point → St}
    (hb : BddAbove (VSet f) ∧ BddAbove (HSet f)) : 0 ≤ NN f :=
  add_nonneg (sSup_VSet_nonneg hb.1) (sSup_HSet_nonneg hb.2)

theorem test_V_le_NN {f : Point → St}
    (hb : BddAbove (VSet f) ∧ BddAbove (HSet f))
    {r : ℝ} (hr : r ∈ VSet f) : r ≤ NN f := by
  have hv := le_csSup hb.1 hr
  have hh := sSup_HSet_nonneg hb.2
  unfold NN
  linarith

theorem test_H_le_NN {f : Point → St}
    (hb : BddAbove (VSet f) ∧ BddAbove (HSet f))
    {r : ℝ} (hr : r ∈ HSet f) : r ≤ NN f := by
  have hh := le_csSup hb.2 hr
  have hv := sSup_VSet_nonneg hb.1
  unfold NN
  linarith

/-- The single-value discriminator; all other nonnegative slots remain in the budget. -/
theorem limit_V_le (a : ℕ → Fin 5 → Point → St) (b : Fin 5 → Point → St) (B : ℝ)
    (hbdd : ∀ n j, BddAbove (VSet (a n j)) ∧ BddAbove (HSet (a n j)))
    (hsum : ∀ n, ∑ j : Fin 5, NN (a n j) ≤ B)
    (hlim : ∀ j p, p ∈ Q0box 0 → Tendsto (fun n => a n j p) atTop (𝓝 (b j p)))
    (j : Fin 5) {r : ℝ} (hr : r ∈ VSet (b j)) : r ≤ B := by
  obtain ⟨v, hv, hcv⟩ := lift_V (hlim j) hr
  apply le_of_tendsto' hcv
  intro n
  have hs : NN (a n j) ≤ ∑ i : Fin 5, NN (a n i) :=
    Finset.single_le_sum (fun i _ => NN_nonneg_raw (hbdd n i)) (Finset.mem_univ j)
  exact (test_V_le_NN (hbdd n j) (hv n)).trans (hs.trans (hsum n))

theorem limit_H_le (a : ℕ → Fin 5 → Point → St) (b : Fin 5 → Point → St) (B : ℝ)
    (hbdd : ∀ n j, BddAbove (VSet (a n j)) ∧ BddAbove (HSet (a n j)))
    (hsum : ∀ n, ∑ j : Fin 5, NN (a n j) ≤ B)
    (hlim : ∀ j p, p ∈ Q0box 0 → Tendsto (fun n => a n j p) atTop (𝓝 (b j p)))
    (j : Fin 5) {r : ℝ} (hr : r ∈ HSet (b j)) : r ≤ B := by
  obtain ⟨v, hv, hcv⟩ := lift_H (hlim j) hr
  apply le_of_tendsto' hcv
  intro n
  have hs : NN (a n j) ≤ ∑ i : Fin 5, NN (a n i) :=
    Finset.single_le_sum (fun i _ => NN_nonneg_raw (hbdd n i)) (Finset.mem_univ j)
  exact (test_H_le_NN (hbdd n j) (hv n)).trans (hs.trans (hsum n))

/-- Simultaneous tests preserve B, rather than losing a factor ten. -/
theorem joint_tests_le (a : ℕ → Fin 5 → Point → St) (b : Fin 5 → Point → St) (B : ℝ)
    (hbdd : ∀ n j, BddAbove (VSet (a n j)) ∧ BddAbove (HSet (a n j)))
    (hsum : ∀ n, ∑ j : Fin 5, NN (a n j) ≤ B)
    (hlim : ∀ j p, p ∈ Q0box 0 → Tendsto (fun n => a n j p) atTop (𝓝 (b j p)))
    (v w : Fin 5 → ℝ) (hv : ∀ j, v j ∈ VSet (b j)) (hw : ∀ j, w j ∈ HSet (b j)) :
    ∑ j : Fin 5, (v j + w j) ≤ B := by
  classical
  choose av hav hcv using fun j => lift_V (hlim j) (hv j)
  choose aw haw hcw using fun j => lift_H (hlim j) (hw j)
  have ht : Tendsto (fun n => ∑ j : Fin 5, (av j n + aw j n)) atTop
      (𝓝 (∑ j : Fin 5, (v j + w j))) :=
    tendsto_finset_sum Finset.univ (fun j _ => (hcv j).add (hcw j))
  apply le_of_tendsto' ht
  intro n
  apply le_trans _ (hsum n)
  apply Finset.sum_le_sum
  intro j _
  exact add_le_add (le_csSup (hbdd n j).1 (hav j n))
    (le_csSup (hbdd n j).2 (haw j n))

/-- The literal frozen X1 statement, intended for X5's Cauchy-difference slots. -/
theorem x1_limit (a : ℕ → Fin 5 → Point → St) (b : Fin 5 → Point → St) (B : ℝ)
    (h0 : 0 ≤ B)
    (hbdd : ∀ n j, BddAbove (VSet (a n j)) ∧ BddAbove (HSet (a n j)))
    (hsum : ∀ n, ∑ j : Fin 5, NN (a n j) ≤ B)
    (hlim : ∀ j p, p ∈ Q0box 0 → Tendsto (fun n => a n j p) atTop (𝓝 (b j p))) :
    (∀ j, BddAbove (VSet (b j)) ∧ BddAbove (HSet (b j))) ∧
      ∑ j : Fin 5, NN (b j) ≤ B := by
  classical
  have hb : ∀ j, BddAbove (VSet (b j)) ∧ BddAbove (HSet (b j)) := fun j =>
    ⟨⟨B, fun _ hr => limit_V_le a b B hbdd hsum hlim j hr⟩,
      ⟨B, fun _ hr => limit_H_le a b B hbdd hsum hlim j hr⟩⟩
  refine ⟨hb, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hvex : ∀ j : Fin 5, ∃ v ∈ VSet (b j), sSup (VSet (b j)) - ε / 10 < v := by
    intro j
    exact exists_lt_of_lt_csSup (s := VSet (b j)) ⟨0, Set.mem_insert _ _⟩ (by linarith)
  have hwex : ∀ j : Fin 5, ∃ w ∈ HSet (b j), sSup (HSet (b j)) - ε / 10 < w := by
    intro j
    exact exists_lt_of_lt_csSup (s := HSet (b j)) ⟨0, Set.mem_insert _ _⟩ (by linarith)
  choose v hv hvl using hvex
  choose w hw hwl using hwex
  have heach : ∀ j, NN (b j) ≤ (v j + w j) + ε / 5 := by
    intro j
    have := hvl j
    have := hwl j
    unfold NN
    linarith
  calc
    ∑ j : Fin 5, NN (b j) ≤ ∑ j : Fin 5, ((v j + w j) + ε / 5) :=
      Finset.sum_le_sum (fun j _ => heach j)
    _ = (∑ j : Fin 5, (v j + w j)) + ε := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ B + ε := add_le_add_right (joint_tests_le a b B hbdd hsum hlim v w hv hw) ε

end KWXprimeX1358
