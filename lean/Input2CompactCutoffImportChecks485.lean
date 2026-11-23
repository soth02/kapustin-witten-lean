import Input2InteriorCompactCutoff059
set_option autoImplicit false
open Filter Set Metric
open scoped Topology ContDiff
namespace Input2CompactCutoffImportChecks485

-- A separate importer retains every original binder and conclusion.
theorem importing_application (K : Set KWSeamm280.X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : KWSeamm280.X3 | 0 < x 2}) :
    ∃ eta : KWSeamm280.X3 → ℝ,
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ {x : KWSeamm280.X3 | 0 < x 2} ∧
      ∀ x ∈ K, eta =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
  Input2InteriorCompactCutoff059.compact_interior_cutoff K hK hKpos

theorem empty_zero :
    ContDiff ℝ ∞ (fun _ : KWSeamm280.X3 => (0 : ℝ)) ∧
    HasCompactSupport (fun _ : KWSeamm280.X3 => (0 : ℝ)) ∧
    tsupport (fun _ : KWSeamm280.X3 => (0 : ℝ)) ⊆ {x | 0 < x 2} ∧
    ∀ x ∈ (∅ : Set KWSeamm280.X3),
      (fun _ : KWSeamm280.X3 => (0 : ℝ)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
  · simp [tsupport, Function.support]
  · intro x hx
    exact False.elim hx

noncomputable def center : KWSeamm280.X3 := fun j => if j = 2 then 2 else 0

theorem center_height : center 2 = 2 := by simp [center]

theorem closed_ball_positive :
    closedBall center (1 / 4 : ℝ) ⊆ {x : KWSeamm280.X3 | 0 < x 2} := by
  intro x hx
  have hc := norm_le_pi_norm (x - center) (2 : Fin 3)
  have hb : ‖x - center‖ ≤ (1 / 4 : ℝ) := hx
  have ha : |x 2 - 2| ≤ (1 / 4 : ℝ) := by
    simpa only [Pi.sub_apply, center_height, Real.norm_eq_abs] using hc.trans hb
  have hl := (abs_le.mp ha).1
  change 0 < x 2
  linarith

theorem closed_ball_nonempty : center ∈ closedBall center (1 / 4 : ℝ) :=
  mem_closedBall_self (by norm_num)

theorem closed_ball_application :
    ∃ eta : KWSeamm280.X3 → ℝ,
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ {x : KWSeamm280.X3 | 0 < x 2} ∧
      ∀ x ∈ closedBall center (1 / 4 : ℝ),
        eta =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
  importing_application _ (isCompact_closedBall _ _) closed_ball_positive

theorem neighborhood_pointwise (eta : KWSeamm280.X3 → ℝ) (x : KWSeamm280.X3)
    (h : eta =ᶠ[𝓝 x] (fun _ => (1 : ℝ))) : eta x = 1 := h.eq_of_nhds

-- The j-th coordinate directional derivative is the Frechet derivative on e_j.
theorem neighborhood_coordinate_derivative (eta : KWSeamm280.X3 → ℝ)
    (x : KWSeamm280.X3) (j : Fin 3)
    (h : eta =ᶠ[𝓝 x] (fun _ => (1 : ℝ))) :
    fderiv ℝ eta x (Pi.single j (1 : ℝ)) = 0 := by
  rw [h.fderiv_eq]
  simp

theorem wall_touch_guard :
    ¬ ({(0 : KWSeamm280.X3)} ⊆ {x : KWSeamm280.X3 | 0 < x 2}) := by
  intro h
  have hz := h (mem_singleton (0 : KWSeamm280.X3))
  exact (lt_irrefl (0 : ℝ)) hz

theorem negative_height_guard :
    ¬ ({(fun _ : Fin 3 => (-1 : ℝ))} ⊆ {x : KWSeamm280.X3 | 0 < x 2}) := by
  intro h
  have hz := h (mem_singleton (fun _ : Fin 3 => (-1 : ℝ)))
  change 0 < (-1 : ℝ) at hz
  norm_num at hz

theorem finite_empty {ι : Type*} (c : ι → KWSeamm280.X3)
    (b : ∀ i, ContDiffBump (c i)) :
    Input2InteriorCompactCutoff059.finiteCutoff ∅ c b = (fun _ => 0) := by
  funext x
  simp only [Input2InteriorCompactCutoff059.finiteCutoff, Finset.prod_empty, sub_self]

theorem singleton_center (c : KWSeamm280.X3) (b : ContDiffBump c) :
    Input2InteriorCompactCutoff059.finiteCutoff {()} (fun _ : Unit => c) (fun _ => b) c = 1 := by
  have hb : b c = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  simp [Input2InteriorCompactCutoff059.finiteCutoff, hb]

theorem singleton_outside (c : KWSeamm280.X3) (b : ContDiffBump c)
    (x : KWSeamm280.X3) (hx : b.rOut ≤ dist x c) :
    Input2InteriorCompactCutoff059.finiteCutoff {()} (fun _ : Unit => c) (fun _ => b) x = 0 := by
  simp [Input2InteriorCompactCutoff059.finiteCutoff, b.zero_of_le_dist hx]

end Input2CompactCutoffImportChecks485
