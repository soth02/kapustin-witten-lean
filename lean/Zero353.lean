import Join443
set_option autoImplicit false
noncomputable section
open Set

namespace KWGmZero
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363
open KWOneSided419

/-- Zero belongs to the literal cut carrier at every index and weight. -/
theorem zero_mem_HmuS1cut (k : ℕ) (mu : ℝ) :
    (0 : MState k) ∈ KWCut443.HmuS1cut k mu := by
  have hLift : lift k (0 : MState k) =
      (fun _ : Point => (0 : KWA1BackgroundInteraction.State)) := by
    funext p
    simp [lift]
  change DifferentiableOn ℝ (lift k (0 : MState k)) Slab ∧
    (0 : MState k) ∈ KWCut443.HmuGCut rS1 k (1/3) mu
  constructor
  · rw [hLift]
    exact differentiableOn_const 0
  · simp only [KWCut443.HmuGCut, Set.mem_setOf_eq, map_zero, Pi.zero_apply, smul_zero]
    refine ⟨differentiableOn_const 0, 0, le_rfl, ?_, ?_⟩
    · simp [KWCut443.C0BoundCut]
    · intro i
      simp [KWCut443.C0BoundCut]

end KWGmZero
