import InteriorMass165
import Reflection166

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise

namespace PoissonMass172
open PoissonC161

noncomputable def sphereMap (L : E ≃ₗᵢ[ℝ] E) (w : S) : S :=
  ⟨L w, by simpa only [Metric.mem_sphere, dist_zero_right, L.norm_map] using w.property⟩

theorem sphereMap_inverse (L : E ≃ₗᵢ[ℝ] E) (w : S) :
    sphereMap L.symm (sphereMap L w) = w := by
  apply Subtype.ext
  exact L.symm_apply_apply w

noncomputable def sphereHomeomorph (L : E ≃ₗᵢ[ℝ] E) : S ≃ₜ S where
  toFun := sphereMap L
  invFun := sphereMap L.symm
  left_inv := sphereMap_inverse L
  right_inv := sphereMap_inverse L.symm
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem cone_preimage (L : E ≃ₗᵢ[ℝ] E) (s : Set S) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, L w, ⟨sphereMap L w, hw, rfl⟩, (L.map_smul r w).symm⟩
  · rintro ⟨r, hr, y, ⟨w, hw, rfl⟩, he⟩
    refine ⟨r, hr, L.symm w, ⟨sphereMap L.symm w, ?_, rfl⟩, ?_⟩
    · change sphereMap L (sphereMap L.symm w) ∈ s
      have hinv : sphereMap L (sphereMap L.symm w) = w := by
        apply Subtype.ext
        exact L.apply_symm_apply w
      rwa [hinv]
    · have he' := congrArg L.symm he
      simpa only [L.symm.map_smul, L.symm_apply_apply] using he'

theorem sphereMap_measurePreserving (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereMap L) area area := by
  have hm : Measurable (sphereMap L) := (sphereHomeomorph L).continuous.measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  change (volume : Measure E).toSphere (sphereMap L ⁻¹' s) =
    (volume : Measure E).toSphere s
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs, cone_preimage]
  congr 1
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

theorem kernel_transport (L : E ≃ₗᵢ[ℝ] E) (x : E) (w : S) :
    areaKernel (L x) (sphereMap L w) = areaKernel x w := by
  have hd : L x - L (w : E) = L (x - (w : E)) := (map_sub L x (w : E)).symm
  simp only [areaKernel, sphereMap, hd, L.norm_map]

theorem mass_transport (L : E ≃ₗᵢ[ℝ] E) (x : E) :
    (∫ w : S, areaKernel (L x) w ∂area) = ∫ w : S, areaKernel x w ∂area := by
  calc
    (∫ w : S, areaKernel (L x) w ∂area) =
        ∫ w : S, areaKernel (L x) (sphereMap L w) ∂area :=
      ((sphereMap_measurePreserving L).integral_comp
        (sphereHomeomorph L).measurableEmbedding _).symm
    _ = ∫ w : S, areaKernel x w ∂area := by simp only [kernel_transport]

end PoissonMass172
