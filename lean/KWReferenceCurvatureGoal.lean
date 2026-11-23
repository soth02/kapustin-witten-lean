import KWExistentialReference
import KWCurvatureMinimum

noncomputable section
open Set MeasureTheory Filter KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWAlignedAugmentedSource KWQuadraticEnergy KWA3OutputL2 KWDataExist212 KWNonlinearStability
namespace KWReferenceCurvature

/-- This is a single choice from the scalar constructed on the two-knot reference geometry. -/
def scalar : KWCoordinateLaplacian.Point → ℝ := Classical.choose KWExistentialSource.reference

abbrev datum : Data := withScalar scalar

theorem scalar_data : ScalarData datum := (Classical.choose_spec KWExistentialSource.reference).1

theorem exists_valid_scalar_minimum_kw_target :
    ∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d :=
  ⟨datum, withScalar_valid scalar, scalar_data, KWAdjointCurvature.minimum_target datum⟩

/-- A physical Good solution controls every smooth correction in its unweighted ball. -/
def SolutionError (d : Data) : Prop :=
    ∃ L : ℝ, 0 < L ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ r : ℝ, 0 < r ∧ C*ρ ≤ r ∧
      ∀ s : Amplitude, amplitudeSize s < ρ → ValidGeometry d s ∧ Unique d r s ∧
        ∃ w : Correction, Good d ε C s w ∧ Competitor d r s w ∧
          ∀ u : Correction, SmoothCorrection u → energy (alignedCorrection d s u) ≤ ENNReal.ofReal r →
            sourceNorm (physicalOutput d s u) < ⊤ ∧
            (energy (alignedCorrection d s u - alignedCorrection d s w)).toReal ≤
              L * (sourceNorm (physicalOutput d s u)).toReal

/-- The physical stability proof accepts the minimum as a parameter, so the
existence and boundary providers are those of the supplied minimum. -/
theorem error_of_minimum (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (minimum : MinimumKWTarget d) : SolutionError d := by
  obtain ⟨ε,hε,hq,C,hC,ρ₀,hρ₀,r₀,hr₀,_,sol⟩ := minimum hd hs
  obtain ⟨L,hL,r₁,hr₁,ρ₁,hρ₁,est⟩ := KWNonlinearStability.physical d hd hs
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let ρ := min ρ₀ (min ρ₁ (r/(C+1)))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ (div_pos hr (by linarith)))
  have hsafe : ρ ≤ r/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
  have budget := KWA3MinimumTargetAssembly.radius_safeguard C r ρ hC hρ.le hsafe
  refine ⟨L,hL,ε,hε,hq,C,hC,ρ,hρ,r,hr,budget,fun s small => ?_⟩
  obtain ⟨hg,⟨w,hw⟩,uniq⟩ := sol s (small.trans_le (min_le_left _ _))
  have cw := good_is_competitor d ε C ρ r s w hC small budget hw
  have incl {v : Correction} (hv : Competitor d r s v) : Competitor d r₀ s v :=
    ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  refine ⟨hg,fun u v hu hv => uniq u v (incl hu) (incl hv),w,hw,cw,fun u hu eu => ?_⟩
  obtain ⟨_,st⟩ := est s (small.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have br : ENNReal.ofReal r ≤ ENNReal.ofReal r₁ := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  obtain ⟨fin,bound,_⟩ := st u w hu cw.1 (eu.trans br) (cw.2.2.2.trans br)
  have norm_eq : sourceNorm (fun p => physicalOutput d s u p - physicalOutput d s w p) =
      sourceNorm (physicalOutput d s u) := by
    rw [← packed_eLpNorm,← packed_eLpNorm]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
    have hp' := KWA3AlignedPullbackSmooth.alignment_maps_halfSpace d s hp
    have zero := (augmented_zero_iff (approximation d s) w (alignment d s p)).mpr
      ⟨cw.2.2.1 _ hp',cw.2.1 _ hp'⟩
    have zero' : physicalOutput d s w p = 0 := by
      change KWA1JetCoefficients.outputMap _ (augmentedSource _ w (alignment d s p)) = 0
      rw [zero,map_zero]
    simp only [zero',sub_zero]
  exact ⟨norm_eq ▸ fin,norm_eq ▸ bound⟩

/-- The named datum used in the Rule-68 existential also has the full error estimate. -/
theorem reference_with_error :
    ValidData datum ∧ ScalarData datum ∧ MinimumKWTarget datum ∧ SolutionError datum := by
  have hm := KWAdjointCurvature.minimum_target datum
  exact ⟨withScalar_valid scalar, scalar_data, hm, error_of_minimum datum (withScalar_valid scalar) scalar_data hm⟩

end KWReferenceCurvature
