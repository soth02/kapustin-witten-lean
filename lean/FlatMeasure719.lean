import RadialAlgebra719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

/-- Flat projected (x,w) area has density tau relative to round upper area.
This is the graph Jacobian dx dw = tau dS, with the original fibre metric. -/
noncomputable def flatPairing (xi eta : Core) : ℝ :=
  ∫ p : Sphere, tau p * ⟪xi.val p, eta.val p⟫_ℝ ∂area

noncomputable def tiltedVec : Space := !₂[3/5, 0, 4/5]

theorem tiltedVec_0 : tiltedVec 0 = (3/5 : ℝ) := rfl
theorem tiltedVec_1 : tiltedVec 1 = (0 : ℝ) := rfl
theorem tiltedVec_2 : tiltedVec 2 = (4/5 : ℝ) := rfl

theorem tiltedVec_norm : ‖tiltedVec‖ = 1 := by
  have h := space_norm_sq tiltedVec
  rw [tiltedVec_0, tiltedVec_1, tiltedVec_2] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg tiltedVec]

noncomputable def tilted : Sphere := ⟨tiltedVec, mem_sphere_zero_iff_norm.mpr tiltedVec_norm⟩

theorem tau_tilted : tau tilted = (4/5 : ℝ) := rfl
theorem tilted_upper : tilted ∈ upper := by
  change (0 : ℝ) < 4/5
  norm_num

theorem coreWitness_tilted : coreWitness.val tilted = fibreWitness := by
  have hb : poleBump (4/5 : ℝ) = 1 := poleBump.one_of_mem_closedBall (by
    change dist (4/5 : ℝ) 1 ≤ (1/4 : ℝ)
    rw [Real.dist_eq, abs_of_nonpos (by norm_num : (4/5 : ℝ)-1 ≤ 0)]
    norm_num)
  simp only [coreWitness, coreWitnessFun, tau_tilted, hb, one_smul]

theorem tau_le_one (p : Sphere) : tau p ≤ 1 := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hc := PiLp.norm_apply_le p.val (2 : Fin 3)
  rw [hn, Real.norm_eq_abs] at hc
  exact (le_abs_self _).trans hc

theorem flat_mass_difference_pos :
    0 < ∫ p : Sphere, (1 - tau p) * ‖coreWitness.val p‖^2 ∂area := by
  have hc : Continuous (fun p : Sphere => (1 - tau p) * ‖coreWitness.val p‖^2) :=
    (continuous_const.sub continuous_tau).mul ((core_continuous coreWitness).norm.pow 2)
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := area)
  apply (integral_pos_iff_support_of_nonneg
    (fun p => mul_nonneg (sub_nonneg.mpr (tau_le_one p)) (sq_nonneg _)) hi).mpr
  have ho : IsOpen (Function.support (fun p : Sphere => (1-tau p)*‖coreWitness.val p‖^2) ∩ upper) :=
    (isOpen_ne_fun hc continuous_const).inter upper_open
  have hp := roundArea_pos_of_isOpen ho (by
    refine ⟨tilted, ?_, tilted_upper⟩
    change (1-tau tilted)*‖coreWitness.val tilted‖^2 ≠ 0
    rw [tau_tilted, coreWitness_tilted, fibreWitness_norm]
    norm_num)
  unfold area
  rw [Measure.restrict_apply' upper_open.measurableSet]
  exact hp

theorem flatPairing_witness_lt : flatPairing coreWitness coreWitness <
    corePairing coreWitness coreWitness := by
  have hc := (core_continuous coreWitness).norm.pow 2
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := area)
  have hj := (continuous_tau.mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := area)
  have he : corePairing coreWitness coreWitness - flatPairing coreWitness coreWitness =
      ∫ p : Sphere, (1-tau p)*‖coreWitness.val p‖^2 ∂area := by
    simp only [corePairing, flatPairing, real_inner_self_eq_norm_sq]
    rw [← integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards [] with p
    ring
  have hp := flat_mass_difference_pos
  rw [← he] at hp
  linarith

theorem flatPairing_ne_round : flatPairing ≠ corePairing := by
  intro h
  have hp := flatPairing_witness_lt
  rw [h] at hp
  exact (lt_irrefl _) hp

end KWKerRealRadialClose719
