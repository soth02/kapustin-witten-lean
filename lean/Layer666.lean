import GreenRep663
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Harm666
open Inner650
abbrev S := sphere (0 : E) 1
noncomputable abbrev σ : Measure S := (volume : Measure E).toSphere

instance : IsFiniteMeasure σ := inferInstance

/-- boundary layer with density `g` and translation kernel `k`. -/
noncomputable def L {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : S → ℝ) (k : E → F) (x : E) : F :=
  ∫ z : S, g z • k ((z : E) - x) ∂σ

lemma sub_ne_zero_of_ball {x : E} (hx : x ∈ ball (0 : E) 1) (z : S) : (z : E) - x ≠ 0 := by
  intro h
  have hz : ‖(z : E)‖ = 1 := by simpa using z.2
  have : (z : E) = x := sub_eq_zero.1 h
  rw [mem_ball_zero_iff, ← this, hz] at hx
  exact lt_irrefl _ hx

lemma norm_sub_ge {x : E} (z : S) : 1 - ‖x‖ ≤ ‖(z : E) - x‖ := by
  have hz : ‖(z : E)‖ = 1 := by simpa using z.2
  have := norm_sub_norm_le (z : E) x
  linarith

lemma norm_sub_le2 {x : E} (hx : x ∈ ball (0 : E) 1) (z : S) : ‖(z : E) - x‖ ≤ 2 := by
  have hz : ‖(z : E)‖ = 1 := by simpa using z.2
  have := norm_sub_le (z : E) x
  rw [mem_ball_zero_iff] at hx
  linarith

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem layer_hasFDerivAt (g : S → ℝ) (hg : Continuous g) (k : E → F)
    (hk : ContDiffOn ℝ 1 k {w | w ≠ 0}) (x0 : E) (hx0 : x0 ∈ ball (0 : E) 1) :
    HasFDerivAt (L g k) (-(L g (fderiv ℝ k) x0)) x0 := by
  have hO : IsOpen {w : E | w ≠ 0} := isOpen_ne
  have hkc : ContinuousOn k {w | w ≠ 0} := hk.continuousOn
  have hk'c : ContinuousOn (fderiv ℝ k) {w | w ≠ 0} := hk.continuousOn_fderiv_of_isOpen hO le_rfl
  have hkd : ∀ w : E, w ≠ 0 → HasFDerivAt k (fderiv ℝ k w) w := fun w hw =>
    ((hk.differentiableOn le_rfl) w hw).differentiableAt (hO.mem_nhds hw) |>.hasFDerivAt
  have hx0n : ‖x0‖ < 1 := mem_ball_zero_iff.1 hx0
  set ε := (1 - ‖x0‖) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hsub : ∀ x ∈ ball x0 ε, x ∈ ball (0 : E) 1 := by
    intro x hx
    rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x x0
    have h2 : ‖x‖ ≤ ‖x0‖ + ‖x - x0‖ := by
      have := norm_add_le x0 (x - x0); simpa using this
    linarith
  -- compact annulus containing all z - x
  set K : Set E := closedBall 0 2 ∩ {w | ε ≤ ‖w‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm)
  have hKO : K ⊆ {w | w ≠ 0} := by
    intro w hw hw0
    have := hw.2; simp only [mem_setOf_eq] at this; rw [hw0, norm_zero] at this; linarith
  have hmemK : ∀ x ∈ ball x0 ε, ∀ z : S, (z : E) - x ∈ K := by
    intro x hx z
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; exact norm_sub_le2 (hsub x hx) z
    · have h1 := norm_sub_ge (x := x) z
      rw [mem_ball, dist_eq_norm] at hx
      have h2 : ‖x‖ ≤ ‖x0‖ + ‖x - x0‖ := by
        have := norm_add_le x0 (x - x0); simpa using this
      show ε ≤ ‖(z:E) - x‖
      rw [hε]; linarith
  obtain ⟨Ck, hCk⟩ := hKc.exists_bound_of_continuousOn (hk'c.mono hKO)
  obtain ⟨Cg, hCg⟩ := (isCompact_univ : IsCompact (univ : Set S)).exists_bound_of_continuousOn hg.continuousOn
  have hcont : ∀ x ∈ ball (0 : E) 1, Continuous (fun z : S => g z • k ((z : E) - x)) := by
    intro x hx
    refine hg.smul ?_
    exact hkc.comp_continuous (continuous_subtype_val.sub continuous_const)
      (fun z => sub_ne_zero_of_ball hx z)
  have hcont' : ∀ x ∈ ball (0 : E) 1, Continuous (fun z : S => g z • -(fderiv ℝ k ((z : E) - x))) := by
    intro x hx
    refine hg.smul (Continuous.neg ?_)
    exact hk'c.comp_continuous (continuous_subtype_val.sub continuous_const)
      (fun z => sub_ne_zero_of_ball hx z)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := σ) (𝕜 := ℝ)
    (F := fun x (z : S) => g z • k ((z : E) - x))
    (F' := fun x (z : S) => g z • -(fderiv ℝ k ((z : E) - x)))
    (x₀ := x0) (bound := fun _ => Cg * Ck) hεpos
    (Filter.eventually_of_mem (ball_mem_nhds x0 hεpos) (fun x hx => (hcont x (hsub x hx)).aestronglyMeasurable))
    ((hcont x0 hx0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont' x0 hx0).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z x hx => by
      show ‖g z • -(fderiv ℝ k ((z : E) - x))‖ ≤ Cg * Ck
      refine (norm_smul_le (g z) (-(fderiv ℝ k ((z : E) - x)) : E →L[ℝ] F)).trans ?_
      rw [norm_neg]
      exact mul_le_mul (hCg z (mem_univ _)) (hCk _ (hmemK x hx z)) (norm_nonneg _)
        ((norm_nonneg _).trans (hCg z (mem_univ _)))))
    (integrable_const _)
    (Filter.Eventually.of_forall (fun z x hx => by
      have hw := hkd _ (sub_ne_zero_of_ball (hsub x hx) z)
      have h1 : HasFDerivAt (fun x : E => (z : E) - x) (-(ContinuousLinearMap.id ℝ E)) x :=
        (hasFDerivAt_id x).const_sub (z : E)
      have h2 := (hw.comp x h1).const_smul (g z)
      convert h2 using 1
      ext v; simp))
  have hint : L g (fderiv ℝ k) x0 = ∫ z : S, g z • fderiv ℝ k ((z : E) - x0) ∂σ := rfl
  convert key using 1
  rw [hint, ← integral_neg]
  simp only [smul_neg]
end Harm666
