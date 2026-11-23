import Cut443
/-! hORD Route A U-J (turn d9c6edb1, v781): the CutReg assembly from floor and interior regularity.
FloorReg781 and InteriorReg781 are transcribed verbatim from HordU3Iface778.lean:65-84 (review 778 F4: they match
444 STATEMENT.md:16-19 and :27 and the actual Cut443 clauses). This module does not import HordU3Iface778. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology ContDiff
namespace HordCutRegAssembly781
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWCut443

/-- 444 STATEMENT.md:16-19 (floor half, p 3 <= 1). -/
def FloorReg781 (k : ℕ) (lam : ℝ) : Prop :=
  ∀ mu : ℝ, lam < mu → mu < 1 → ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam,
    let F : Point → KWA1BackgroundInteraction.State := fun p => rS1 (p 3) ^ (-mu) • T268 k u p
    let G : Fin 4 → Point → KWA1BackgroundInteraction.State := fun i p => rS1 (p 3) • fderiv ℝ F p (Pi.single i 1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Q0box k, p 3 ≤ 1 →
      (‖F p‖ ≤ C ∧ ∀ i, ‖G i p‖ ≤ C) ∧
      ∀ q ∈ Qcut k, dist p q ≤ rS1 (p 3) / 2 →
        ‖F p - F q‖ ≤ C * (dist p q / rS1 (p 3)) ^ (1/3 : ℝ) ∧
        ∀ i, ‖G i p - G i q‖ ≤ C * (dist p q / rS1 (p 3)) ^ (1/3 : ℝ)

/-- 444 STATEMENT.md:27 (R444-c, interior half, p ∈ Qcut, 1 <= p 3). -/
def InteriorReg781 (k : ℕ) (lam : ℝ) : Prop :=
  ∀ mu : ℝ, lam < mu → mu < 1 → ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam,
    let F : Point → KWA1BackgroundInteraction.State := fun p => rS1 (p 3) ^ (-mu) • T268 k u p
    let G : Fin 4 → Point → KWA1BackgroundInteraction.State := fun i p => rS1 (p 3) • fderiv ℝ F p (Pi.single i 1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Qcut k, 1 ≤ p 3 →
      (‖F p‖ ≤ C ∧ ∀ i, ‖G i p‖ ≤ C) ∧
      ∀ q ∈ Qcut k, dist p q ≤ rS1 (p 3) / 2 →
        ‖F p - F q‖ ≤ C * (dist p q / rS1 (p 3)) ^ (1/3 : ℝ) ∧
        ∀ i, ‖G i p - G i q‖ ≤ C * (dist p q / rS1 (p 3)) ^ (1/3 : ℝ)

/-- Step 3 of the plan: a floor bound (p 3 <= 1, base point in Q0box) and an interior bound (1 <= p 3, base point
in Qcut) glue to `C0BoundCut` on all of Qcut with the larger constant (split on `le_total (p 3) 1`). -/
theorem c0BoundCut_glue {E : Type*} [NormedAddCommGroup E] {k : ℕ} {Cf Ci : ℝ} {f : Point → E}
    (hf : ∀ p ∈ Q0box k, p 3 ≤ 1 → ‖f p‖ ≤ Cf ∧ ∀ q ∈ Qcut k, dist p q ≤ rS1 (p 3) / 2 →
        ‖f p - f q‖ ≤ Cf * (dist p q / rS1 (p 3)) ^ (1/3 : ℝ))
    (hi : ∀ p ∈ Qcut k, 1 ≤ p 3 → ‖f p‖ ≤ Ci ∧ ∀ q ∈ Qcut k, dist p q ≤ rS1 (p 3) / 2 →
        ‖f p - f q‖ ≤ Ci * (dist p q / rS1 (p 3)) ^ (1/3 : ℝ)) :
    C0BoundCut rS1 k (1/3) (max Cf Ci) f := by
  have hw : ∀ p ∈ Qcut k, ∀ q : Point, 0 ≤ (dist p q / rS1 (p 3)) ^ (1/3 : ℝ) := fun p hp q =>
    Real.rpow_nonneg (div_nonneg dist_nonneg (rS1_pos hp.1.2.1).le) _
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases le_total (p 3) 1 with h | h
    · exact (hf p hp.1 h).1.trans (le_max_left _ _)
    · exact (hi p hp h).1.trans (le_max_right _ _)
  · rcases le_total (p 3) 1 with h | h
    · exact ((hf p hp.1 h).2 q hq hpq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw p hp q))
    · exact ((hi p hp h).2 q hq hpq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw p hp q))

/-- Step 2 of the plan: the weighted field is differentiable on Q0box (XlamW first conjunct, `rS1_pos` at
`0 < p 3`, `rS1_contDiff`, rpow at a positive base). -/
theorem differentiableOn_weighted (k : ℕ) (mu : ℝ) (u : MState k)
    (hT : DifferentiableOn ℝ (T268 k u) (Q0box k)) :
    DifferentiableOn ℝ (fun p : Point => rS1 (p 3) ^ (-mu) • T268 k u p) (Q0box k) := by
  intro p hp
  have hr : 0 < rS1 (p 3) := rS1_pos hp.2.1
  have hrs : Differentiable ℝ rS1 :=
    (rS1_contDiff (n := 1)).differentiable le_rfl
  have h3 : DifferentiableAt ℝ (fun p : Point => p 3) p := by
    fun_prop
  have h1 : DifferentiableAt ℝ (fun p : Point => rS1 (p 3)) p := hrs.differentiableAt.comp p h3
  exact ((h1.rpow_const (Or.inl hr.ne')).differentiableWithinAt).smul (hT p hp)

/-- U-J (778 CONTRACT.md:262-279; R444-d / R477-c assembly). -/
theorem cutReg_of_floor_interior (k : ℕ) (lam : ℝ) :
    FloorReg781 k lam → InteriorReg781 k lam → KWCut443.CutReg k lam := by
  intro hF hI mu hlm hm1 u hu
  obtain ⟨Cf, hCf, hf⟩ := hF mu hlm hm1 u hu
  obtain ⟨Ci, hCi, hi⟩ := hI mu hlm hm1 u hu
  have hXS : u ∈ XlamSW rS1 k lam := hu.1
  refine ⟨hXS.1, differentiableOn_weighted k mu u hXS.2.1, max Cf Ci, le_max_of_le_left hCf, ?_, fun i => ?_⟩
  · exact c0BoundCut_glue (fun p hp h => ⟨(hf p hp h).1.1, fun q hq hpq => ((hf p hp h).2 q hq hpq).1⟩)
      (fun p hp h => ⟨(hi p hp h).1.1, fun q hq hpq => ((hi p hp h).2 q hq hpq).1⟩)
  · exact c0BoundCut_glue (fun p hp h => ⟨(hf p hp h).1.2 i, fun q hq hpq => ((hf p hp h).2 q hq hpq).2 i⟩)
      (fun p hp h => ⟨(hi p hp h).1.2 i, fun q hq hpq => ((hi p hp h).2 q hq hpq).2 i⟩)

end HordCutRegAssembly781
