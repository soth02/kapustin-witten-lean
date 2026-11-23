import KerRealStep5RowA7PompeiuZeroDisk789

/-! Actual spatial-measure Fubini step for the A7 disk route.
All functions are on the literal Fin 3 → ℝ carrier. -/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA7PompeiuZeroDisk789
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation MeasureTheory Set
open scoped ENNReal Topology

noncomputable def heightPlaneEquiv : SpatialPoint ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

theorem heightPlaneEquiv_symm_apply (tq : ℝ × (Fin 2 → ℝ)) :
    heightPlaneEquiv.symm tq = ![tq.2 0, tq.2 1, tq.1] := by
  ext j
  fin_cases j <;>
    simp [heightPlaneEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth, Fin.succAboveCases]
  exact congrArg tq.2 (Fin.ext rfl)

theorem heightPlane_preimage :
    heightPlaneEquiv.symm ⁻¹' spatialH = (Ioi (0 : ℝ)) ×ˢ (univ : Set (Fin 2 → ℝ)) := by
  ext tq
  simp [heightPlaneEquiv_symm_apply, spatialH]

theorem heightPlane_measurePreserving :
    MeasurePreserving heightPlaneEquiv.symm
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin 2 → ℝ)))
      spatialMeasure := by
  have h : MeasurePreserving heightPlaneEquiv.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have hr := h.restrict_preimage_emb heightPlaneEquiv.symm.measurableEmbedding spatialH
  rw [heightPlane_preimage] at hr
  change MeasurePreserving heightPlaneEquiv.symm
    (((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))).restrict
      ((Ioi (0 : ℝ)) ×ˢ univ)) (volume.restrict spatialH) at hr
  simpa only [spatialMeasure, ← Measure.prod_restrict, Measure.restrict_univ] using hr

/-- Global L² gives integrability of the horizontal energy for almost every
height; this guards against totalized nonintegrable Bochner integrals. -/
theorem height_energy_slices_integrable (b : SpatialPoint → PairValue)
    (hb : MemLp (heightDivide 1 b) 2 spatialMeasure) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2) := by
  have hi := hb.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hp := (heightPlane_measurePreserving.integrable_comp hi.aestronglyMeasurable).mpr hi
  simpa only [Function.comp_apply, heightPlaneEquiv_symm_apply] using hp.prod_right_ae

/-- The height majorant is obtained from the original inverse-height MemLp
guard, rather than supplied as an additional analytic hypothesis. -/
theorem height_energy_integrable (b : SpatialPoint → PairValue)
    (hb : MemLp (heightDivide 1 b) 2 spatialMeasure) :
    IntegrableOn (fun y : ℝ => ∫ q : Fin 2 → ℝ,
      ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2) (Ioi 0) := by
  have hi := hb.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hp := (heightPlane_measurePreserving.integrable_comp hi.aestronglyMeasurable).mpr hi
  simpa only [Function.comp_apply, heightPlaneEquiv_symm_apply] using hp.integral_prod_left

/-- The constants from the qualified written disk estimate, after extending
the disk integrals to the whole horizontal plane. This is integrability only;
the missing disk point-evaluation inequality is not assumed or asserted. -/
theorem pompeiu_majorant_integrable (M : ℝ) (b c : SpatialPoint → PairValue)
    (hb : MemLp (heightDivide 1 b) 2 spatialMeasure)
    (hc : MemLp (heightDivide 1 c) 2 spatialMeasure) :
    IntegrableOn (fun y : ℝ =>
      (Real.exp (2 * M) / Real.pi) * (∫ q : Fin 2 → ℝ,
        ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
      (32 / Real.pi) * (∫ q : Fin 2 → ℝ,
        ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2)) (Ioi 0) :=
  ((height_energy_integrable c hc).const_mul _).add
    ((height_energy_integrable b hb).const_mul _)

theorem horizontal_volume_univ : (volume : Measure (Fin 2 → ℝ)) univ = ∞ := by
  rw [volume_pi, Measure.pi_univ]
  simp [Fin.prod_univ_two, Real.volume_univ]

/-- In particular the nonzero constant fixture of review 779 fails the
original b inverse-height MemLp guard. This is a concrete domain rejection,
not merely the observation that its strand values are nonzero. -/
theorem constant_inverse_height_not_memLp (u : PairValue) (hu : u ≠ 0) :
    ¬ MemLp (heightDivide 1 (fun _ : SpatialPoint => u)) 2 spatialMeasure := by
  intro hb
  obtain ⟨y, hy, hi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp : (volume : Measure ℝ) (Ioi 0) ≠ 0)
    (height_energy_slices_integrable _ hb)
  have hc : Integrable (fun _ : Fin 2 → ℝ => ‖y⁻¹ • u‖ ^ 2) := by
    simpa only [heightDivide, Matrix.cons_val, Fin.reduceFinMk, pow_one] using hi
  rcases integrable_const_iff.mp hc with hz | hfinite
  · have hzero : y⁻¹ • u = 0 := norm_eq_zero.mp (pow_eq_zero hz)
    exact (smul_ne_zero (inv_ne_zero (ne_of_gt hy)) hu) hzero
  · have hlt := hfinite.measure_univ_lt_top
    simpa only [horizontal_volume_univ, lt_self_iff_false] using hlt

end KerRealStep5RowA7PompeiuZeroDisk789
