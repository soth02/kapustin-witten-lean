import KerRealGreenDifferential954
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace KerRealCubicalFaceScaling958
abbrev Face := Fin 2 → ℝ
noncomputable def faceCube (s : ℝ) : Set Face :=
  Set.Icc (fun _ => -s) (fun _ => s)

/-- The diagonal linear map with constant entry `eps` on `Face = Fin 2 → ℝ` acts by `eps • w`. -/
theorem diagonal_eps_toLin' (eps : ℝ) :
    (Matrix.toLin' (Matrix.diagonal (fun _ : Fin 2 => eps)) : Face → Face) =
      fun w : Face => eps • w := by
  funext w
  ext i
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- The determinant of the two-dimensional diagonal `eps` matrix is `eps ^ 2`. -/
theorem det_diagonal_eps (eps : ℝ) :
    Matrix.det (Matrix.diagonal (fun _ : Fin 2 => eps)) = eps ^ 2 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two, sq]

/-- For `0 < eps`, the determinant of the two-dimensional diagonal `eps` matrix is positive. -/
theorem det_diagonal_eps_pos {eps : ℝ} (heps : 0 < eps) :
    0 < Matrix.det (Matrix.diagonal (fun _ : Fin 2 => eps)) := by
  rw [det_diagonal_eps]
  exact sq_pos_of_pos heps

/-- For `0 < eps`, the preimage of `faceCube eps = [-eps, eps]^2` under `w ↦ eps • w` is
literally `faceCube 1 = [-1, 1]^2`. -/
theorem preimage_smul_faceCube {eps : ℝ} (heps : 0 < eps) :
    (fun w : Face => eps • w) ⁻¹' faceCube eps = faceCube 1 := by
  ext w
  simp only [faceCube, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := h1 i
      nlinarith
    · have hi := h2 i
      nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := h1 i
      nlinarith
    · have hi := h2 i
      nlinarith

/-- Rescaling by `eps > 0` maps `faceCube 1` into `faceCube eps`. -/
theorem mapsTo_smul_faceCube {eps : ℝ} (heps : 0 < eps) :
    Set.MapsTo (fun w : Face => eps • w) (faceCube 1) (faceCube eps) := by
  intro w hw
  rw [← Set.mem_preimage, preimage_smul_faceCube heps]
  exact hw

/-- Pushforward direction on `Face = Fin 2 → ℝ`: ambient product `volume` equals `eps ^ 2` times
the pushforward of `volume` under `w ↦ eps • w`. -/
theorem volume_eq_smul_map_smul {eps : ℝ} (heps : 0 < eps) :
    (volume : Measure Face) =
      ENNReal.ofReal (eps ^ 2) • Measure.map (fun w : Face => eps • w) (volume : Measure Face) := by
  have hdet_pos := det_diagonal_eps_pos heps
  have hmap := Real.smul_map_diagonal_volume_pi (D := fun _ : Fin 2 => eps) (ne_of_gt hdet_pos)
  rw [det_diagonal_eps, abs_of_pos (sq_pos_of_pos heps), diagonal_eps_toLin'] at hmap
  exact hmap.symm

/-- Every point on the plane `q j = c` with `c ≠ 0` excludes the origin in `Z = Fin 3 → ℝ`. -/
theorem insertNth_ne_zero_of_ne_zero (j : Fin 3) {c : ℝ} (hc : c ≠ 0) (w : Face) :
    (Fin.insertNth j c w : KerRealE1SymbolBridge924.Z) ≠ 0 := by
  intro h
  have hj : (Fin.insertNth j c w : KerRealE1SymbolBridge924.Z) j = 0 := by
    rw [h]
    rfl
  rw [Fin.insertNth_apply_same] at hj
  exact hc hj

/-- For `0 < eps`, both signed face offsets `if positive then eps else -eps` are nonzero. -/
theorem signed_eps_ne_zero {eps : ℝ} (heps : 0 < eps) (positive : Bool) :
    (if positive then eps else -eps) ≠ 0 := by
  cases positive <;> simp [ne_of_gt heps]

/-- Off the origin (`c ≠ 0`), the `j`-th component of `greenField phi` restricted to the plane
`Fin.insertNth j c` is continuous on all of `Face`. -/
theorem green_face_continuous
    (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    {c : ℝ} (hc : c ≠ 0) (j : Fin 3) :
    Continuous (fun w : Face =>
      KerRealGreenDifferential954.greenField phi (Fin.insertNth j c w) j) := by
  rw [continuous_iff_continuousAt]
  intro w
  have hins : Continuous (fun x : Face => (Fin.insertNth j c x : KerRealE1SymbolBridge924.Z)) :=
    Continuous.finInsertNth j continuous_const continuous_id
  have hgf : ContinuousAt (KerRealGreenDifferential954.greenField phi) (Fin.insertNth j c w) :=
    (KerRealGreenDifferential954.green_differential phi hphi (Fin.insertNth j c w)
      (insertNth_ne_zero_of_ne_zero j hc w)).1.continuousAt
  exact (continuous_apply j).continuousAt.comp (hgf.comp hins.continuousAt)

theorem cube_integral_scale
    (eps : ℝ) (heps : 0 < eps) (f : Face → ℝ)
    (hf : ContinuousOn f (faceCube eps)) :
    IntegrableOn f (faceCube eps) (volume : Measure Face) ∧
    IntegrableOn (fun w => f (eps • w)) (faceCube 1) (volume : Measure Face) ∧
    (∫ w in faceCube eps, f w) =
      eps ^ 2 * (∫ w in faceCube 1, f (eps • w)) := by
  have hint_eps : IntegrableOn f (faceCube eps) (volume : Measure Face) :=
    hf.integrableOn_Icc
  have hcont_unit : ContinuousOn (fun w : Face => f (eps • w)) (faceCube 1) :=
    hf.comp (continuous_const.smul continuous_id).continuousOn (mapsTo_smul_faceCube heps)
  have hint_unit : IntegrableOn (fun w => f (eps • w)) (faceCube 1) (volume : Measure Face) :=
    hcont_unit.integrableOn_Icc
  refine ⟨hint_eps, hint_unit, ?_⟩
  have hemb : MeasurableEmbedding (fun w : Face => eps • w) :=
    (Homeomorph.smulOfNeZero eps (ne_of_gt heps)).measurableEmbedding
  calc
    (∫ w in faceCube eps, f w)
        = ∫ w in faceCube eps, f w ∂(ENNReal.ofReal (eps ^ 2) •
            Measure.map (fun w : Face => eps • w) (volume : Measure Face)) := by
          conv_lhs => rw [volume_eq_smul_map_smul heps]
    _ = eps ^ 2 * ∫ w in faceCube eps, f w ∂(Measure.map (fun w : Face => eps • w) (volume : Measure Face)) := by
          rw [Measure.restrict_smul, integral_smul_measure,
            ENNReal.toReal_ofReal (sq_nonneg eps), smul_eq_mul]
    _ = eps ^ 2 * (∫ w in faceCube 1, f (eps • w)) := by
          rw [hemb.setIntegral_map, preimage_smul_faceCube heps]

theorem green_face_integral_scale
    (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (eps : ℝ) (heps : 0 < eps) (j : Fin 3) (positive : Bool) :
    let c : ℝ := if positive then eps else -eps
    let f : Face → ℝ := fun w =>
      KerRealGreenDifferential954.greenField phi (Fin.insertNth j c w) j
    IntegrableOn f (faceCube eps) (volume : Measure Face) ∧
    IntegrableOn (fun w => f (eps • w)) (faceCube 1) (volume : Measure Face) ∧
    (∫ w in faceCube eps, f w) =
      eps ^ 2 * (∫ w in faceCube 1, f (eps • w)) := by
  dsimp only
  exact cube_integral_scale eps heps _
    (green_face_continuous phi hphi (signed_eps_ne_zero heps positive) j).continuousOn
end KerRealCubicalFaceScaling958
