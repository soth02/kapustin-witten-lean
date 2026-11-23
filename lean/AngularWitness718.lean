import AngularOperator718

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialBind718
open KWKerRealSourceBindCore717 Set MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology

/-- The frame numerator, viewed as a linear function of its base coordinate.
This is used only to calculate a genuine tangent jet at the retained pole. -/
noncomputable def frameLinear (e : ℝ) (v : V) : Space →L[ℝ] V :=
  (EuclideanSpace.proj 2).smulRight v +
    e • (EuclideanSpace.proj 0).smulRight (gamma1 v) +
    e • (EuclideanSpace.proj 1).smulRight (gamma2 v)

theorem frameLinear_apply (e : ℝ) (v : V) (q : Space) :
    frameLinear e v q = frame e q v := by
  simp [frameLinear, frame, smul_smul, mul_comm]

noncomputable def witnessInvExtension (q : Space) : V :=
  frame (-1) q (poleBump (q 2) • fibreWitness)

theorem witnessInvExtension_smooth : ContDiff ℝ ∞ witnessInvExtension := by
  apply frame_smooth
  exact (poleBump.contDiff.comp (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).contDiff).smul
    contDiff_const

theorem witnessInvExtension_trace (p : Sphere) :
    witnessInvExtension p.val = (UinvCore coreWitness).val p := rfl

theorem witnessInvExtension_deriv :
    HasFDerivAt witnessInvExtension (frameLinear (-1) fibreWitness) northVec := by
  have hc : Tendsto (fun q : Space => q 2) (𝓝 northVec) (𝓝 (1 : ℝ)) := by
    simpa [northVec] using
      (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.tendsto northVec
  have hb := poleBump.eventuallyEq_one.comp_tendsto hc
  apply (frameLinear (-1) fibreWitness).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [hb] with q hq
  change poleBump (q 2) = 1 at hq
  simp only [witnessInvExtension, hq, one_smul, frameLinear_apply]

@[simp] theorem diagonalAd_zero_left (v : V) : diagonalAd 0 v = 0 := by
  ext ⟨r,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket]

theorem witnessInv_nabla_north (i : Fin 3) :
    nablaS (UinvCore coreWitness) north i =
      (if i = 0 then -gamma1 fibreWitness else if i = 1 then -gamma2 fibreWitness else 0) := by
  rw [nablaS_with_any_extension (UinvCore coreWitness) witnessInvExtension_smooth
    witnessInvExtension_trace]
  rw [show north.val = northVec from rfl, witnessInvExtension_deriv.fderiv]
  fin_cases i <;>
    simp [connection, north, northVec, tangentProjection, sigma, frameLinear,
      PiLp.inner_apply, Fin.sum_univ_succ]

theorem witnessInv_value_north : (UinvCore coreWitness).val north = fibreWitness := by
  change Uinv north (coreWitness.val north) = fibreWitness
  rw [Uinv_north, coreWitness_at_north]

theorem scaledHiggs_north (i : Fin 3) :
    scaledHiggs north i = if i = 2 then -(3/2 : ℝ) • sigma 2 else 0 := by
  have hh := modelHiggs_scaled north i
  rw [tau_north, inv_one, one_smul] at hh
  rw [← hh]
  fin_cases i
  · change modelHiggs northVec 0 = 0
    exact modelHiggs_north_1
  · change modelHiggs northVec 1 = 0
    exact modelHiggs_north_2
  · change modelHiggs northVec 2 = -(3/2 : ℝ) • sigma 2
    exact modelHiggs_north_3

/- The attempted final pole-Higgs calculation and its two downstream Omega
value declarations are retained in attempts/08-witness/AngularWitness718.lean.
They are NOT part of the built partial packet. The frozen non-improvement
stop rule was reached; no mathematical correction was made after that point. -/

/-- Named zero member for semantic tests on the source core. -/
noncomputable def zeroCore : Core := ⟨0, ⟨⟨0, contDiff_const, fun _ => rfl⟩,
  HasCompactSupport.of_compactSpace _, by
    change closure (Function.support (0 : Sphere → V)) ⊆ upper
    simp⟩⟩

theorem coreL2_zero : coreL2 zeroCore = 0 := by
  unfold coreL2 continuousL2
  apply MemLp.toLp_zero

theorem coreL2_witness_nonzero : coreL2 coreWitness ≠ 0 := by
  intro h
  have hp := corePairing_witness_pos
  rw [← coreL2_inner, h, inner_zero_left] at hp
  exact (lt_irrefl 0) hp

/-- A constant nonzero map is not symmetric at this SAME core, measure and
inclusion. This refutes a changed proposition, not merely an old proof script. -/
theorem constant_omega_not_symmetric :
    ¬ KWKerRealImports715.OmegaSymmetric coreL2 (fun _ : Core => coreL2 coreWitness) := by
  intro h
  have hh := h zeroCore coreWitness
  rw [coreL2_zero, inner_zero_left] at hh
  have hp := corePairing_witness_pos
  rw [← coreL2_inner, hh] at hp
  exact (lt_irrefl 0) hp

end KWKerRealRadialBind718
