import Input1CompletedFrame039
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1FrameCorrectionTest041
open scoped ContDiff

/-- Ambient polynomial tangent field `q ↦ sigma j - ⟪q, sigma j⟫ q`.
On the sphere it is `tangentProjection p (sigma j)` (CONTRACT041 line 5). -/
noncomputable def ambientTangent (j : Fin 3) (q : Space) : Space :=
  sigma j - (inner q (sigma j) : ℝ) • q

theorem ambientTangent_smooth (j : Fin 3) : ContDiff ℝ ∞ (ambientTangent j) :=
  contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

theorem ambientTangent_restrict (j : Fin 3) (p : Sphere) :
    ambientTangent j p.val = tangentProjection p (sigma j) := rfl

/-- The polynomial ambient multiplier applied to the ambient extension of `eta`. -/
noncomputable def correctionAmbient (eta : Core) (j : Fin 3) (q : Space) : V :=
  frame 1 (ambientTangent j q) (ambientExtension eta q)

theorem correctionAmbient_smooth (eta : Core) (j : Fin 3) :
    ContDiff ℝ ∞ (correctionAmbient eta j) := by
  have hF := ambientExtension_smooth eta
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => ambientTangent j q i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (ambientTangent_smooth j)
  exact ((hc 2).smul hF).add
    (((contDiff_const.mul (hc 0)).smul (gamma1.contDiff.comp hF))) |>.add
    ((contDiff_const.mul (hc 1)).smul (gamma2.contDiff.comp hF))

/-- The correction section on the sphere. -/
noncomputable def correctionFun (eta : Core) (j : Fin 3) (p : Sphere) : V :=
  frame 1 (tangentProjection p (sigma j)) (eta.val p)

theorem correction_smooth (eta : Core) (j : Fin 3) :
    SmoothSection (correctionFun eta j) := by
  refine ⟨correctionAmbient eta j, correctionAmbient_smooth eta j, ?_⟩
  intro p
  show frame 1 (ambientTangent j p.val) (ambientExtension eta p.val) = _
  rw [ambientExtension_restrict, ambientTangent_restrict]
  rfl

/-- Support containment in the ORIGINAL test support: the multiplier is linear
in the fibre value, so it vanishes wherever `eta` vanishes. -/
theorem correction_tsupport_subset (eta : Core) (j : Fin 3) :
    tsupport (correctionFun eta j) ⊆ tsupport eta.val := by
  apply closure_minimal ?_ (isClosed_tsupport eta.val)
  intro p hp
  apply subset_closure
  intro hz
  exact hp (by simp only [correctionFun, hz, frame_zero])

theorem correction_isCore (eta : Core) (j : Fin 3) : IsCore (correctionFun eta j) :=
  ⟨correction_smooth eta j, HasCompactSupport.of_compactSpace _,
    Set.Subset.trans (correction_tsupport_subset eta j) eta.property.2.2⟩

/-- The correction test, as an element of the SAME `Core`. -/
noncomputable def correctionCore (eta : Core) (j : Fin 3) : Core :=
  ⟨correctionFun eta j, correction_isCore eta j⟩

theorem correction_test_exists (eta : Core) (j : Fin 3) :
    ∃ etaPlus : Core, ∀ p : Sphere,
      etaPlus.val p = frame 1 (tangentProjection p (sigma j)) (eta.val p) :=
  ⟨correctionCore eta j, fun _ => rfl⟩

/-! Pole discriminator: eta = coreWitness, j = 0, p = north. -/

theorem tangentProjection_north_sigma0 : tangentProjection north (sigma 0) = sigma 0 := by
  ext i
  fin_cases i <;> simp [tangentProjection, north, northVec, sigma]

theorem frame_one_sigma0 (v : V) : frame 1 (sigma 0) v = gamma1 v := by
  simp [frame, sigma]

theorem correction_at_north :
    (correctionCore coreWitness 0).val north = gamma1 fibreWitness := by
  change frame 1 (tangentProjection north (sigma 0)) (coreWitness.val north) = _
  rw [tangentProjection_north_sigma0, frame_one_sigma0, coreWitness_at_north]

theorem gamma1_fibreWitness_ne : gamma1 fibreWitness ≠ 0 := by
  intro h
  have h2 := gamma1_sq fibreWitness
  rw [h, map_zero] at h2
  exact fibreWitness_ne (neg_eq_zero.mp h2.symm)

theorem correction_at_north_ne_zero : (correctionCore coreWitness 0).val north ≠ 0 := by
  rw [correction_at_north]; exact gamma1_fibreWitness_ne

/-- A flipped frame sign (`frame (-1)`, i.e. `Uinv`-type) gives a different value at the pole. -/
theorem correction_at_north_ne_flip :
    (correctionCore coreWitness 0).val north ≠
      frame (-1) (tangentProjection north (sigma 0)) (coreWitness.val north) := by
  rw [correction_at_north, tangentProjection_north_sigma0, coreWitness_at_north]
  intro h
  have h' : frame (-1) (sigma 0) fibreWitness = -gamma1 fibreWitness := by
    simp [frame, sigma]
  rw [h'] at h
  have h2 : (2 : ℝ) • gamma1 fibreWitness = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact gamma1_fibreWitness_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- The pole is inside the test's support. -/
theorem north_mem_correction_support :
    north ∈ Function.support (correctionCore coreWitness 0).val :=
  correction_at_north_ne_zero

end Input1FrameCorrectionTest041
