import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Metric MeasureTheory
open scoped Pointwise ENNReal

noncomputable section
namespace SphereMeasure1417
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev S (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

noncomputable def sphereMap (R : E ≃ₗᵢ[ℝ] E) (n : S E) : S E :=
  ⟨R n, by simpa only [mem_sphere_zero_iff_norm, R.norm_map] using n.property⟩

theorem cone_preimage (R : E ≃ₗᵢ[ℝ] E) (f : S E → S E)
    (hf : ∀ n, (f n : E) = R n) (s : Set (S E)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (f ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨r, hr, R n, ⟨f n, hn, hf n⟩, (R.map_smul r n).symm⟩
  · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, hx⟩
    let m : S E := sphereMap R.symm n
    have hm : f m = n := by
      apply Subtype.ext
      rw [hf]
      exact R.apply_symm_apply n
    refine ⟨r, hr, (m : E), ⟨m, ?_, rfl⟩, ?_⟩
    · change f m ∈ s
      rwa [hm]
    · apply R.injective
      change R (r • R.symm n) = R x
      simpa only [R.map_smul, sphereMap, LinearIsometryEquiv.apply_symm_apply] using hx

theorem toSphere_measurePreserving (R : E ≃ₗᵢ[ℝ] E) (f : S E → S E)
    (hf : ∀ n, (f n : E) = R n) :
    MeasurePreserving f (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  have hc : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous (fun n : S E => (f n : E))
    have he : (fun n : S E => (f n : E)) = (fun n : S E => R (n : E)) := funext hf
    rw [he]
    exact R.continuous.comp continuous_subtype_val
  refine ⟨hc.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hc.measurable hs,
    Measure.toSphere_apply' _ (hc.measurable hs), Measure.toSphere_apply' _ hs,
    cone_preimage R f hf s]
  congr 1
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

theorem toSphere_restrict_measurePreserving (R : E ≃ₗᵢ[ℝ] E) (f : S E → S E)
    (hf : ∀ n, (f n : E) = R n) (Z : Set (S E)) (hZ : MeasurableSet Z)
    (hInv : f ⁻¹' Z = Z) :
    MeasurePreserving f ((volume : Measure E).toSphere.restrict Z)
      ((volume : Measure E).toSphere.restrict Z) := by
  have h := (toSphere_measurePreserving R f hf).restrict_preimage hZ
  rwa [hInv] at h

theorem identity_fixture :
    MeasurePreserving (id : S E → S E) (volume : Measure E).toSphere
      (volume : Measure E).toSphere :=
  toSphere_measurePreserving (LinearIsometryEquiv.refl ℝ E) id (fun _ => rfl)

end SphereMeasure1417
