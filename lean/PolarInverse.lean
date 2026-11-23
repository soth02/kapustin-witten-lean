import CCorePolarSupport

/-! Review repair: the full measurable upper-half-space inverse and compact caps. -/
noncomputable section

namespace KWCReview008Completion

open Set Metric MeasureTheory
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWPhysPolar KWCorePolarSupport

abbrev UpperSpace := {z : SpatialPoint // 0 < z 2}
abbrev UpperDirection := {u : sphere (0 : E3) 1 // u ∈ Splus}

instance : OpensMeasurableSpace UpperSpace :=
  Subtype.opensMeasurableSpace {z : SpatialPoint | 0 < z 2}

theorem dirOf_mem_Splus (z : SpatialPoint) (hz : 0 < z 2) :
    dirOf z hz ∈ Splus := by
  show 0 < (rad z)⁻¹ * z 2
  exact mul_pos (inv_pos.mpr (rad_pos_of_height hz)) hz

theorem dirOf_continuous : Continuous (fun z : UpperSpace => dirOf z.1 z.2) := by
  apply Continuous.subtype_mk
  have hr : Continuous (fun z : UpperSpace => rad z.1) :=
    rad_continuous.comp continuous_subtype_val
  have he : Continuous (fun z : UpperSpace => toE z.1) :=
    (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
  exact (hr.inv₀ (fun z => ne_of_gt (rad_pos_of_height z.2))).smul he

noncomputable def upperInverse (z : UpperSpace) : UpperDirection × Ioi (0 : ℝ) :=
  (⟨dirOf z.1 z.2, dirOf_mem_Splus z.1 z.2⟩, radOf z.1 z.2)

theorem upperInverse_continuous : Continuous upperInverse := by
  apply Continuous.prodMk
  · exact dirOf_continuous.subtype_mk _
  · exact (rad_continuous.comp continuous_subtype_val).subtype_mk _

theorem dirOf_measurable : Measurable (fun z : UpperSpace => dirOf z.1 z.2) :=
  dirOf_continuous.measurable

theorem upperInverse_measurable : Measurable upperInverse :=
  upperInverse_continuous.measurable

noncomputable def upperPolar (p : UpperDirection × Ioi (0 : ℝ)) : UpperSpace :=
  ⟨polar (p.1.1, p.2), polar_height_pos p.1.2⟩

theorem upperPolar_inverse (z : UpperSpace) : upperPolar (upperInverse z) = z := by
  apply Subtype.ext
  exact polar_dirOf_radOf z.1 z.2

theorem upperInverse_polar (p : UpperDirection × Ioi (0 : ℝ)) :
    upperInverse (upperPolar p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    exact dirOf_polar p.2.2 p.1.1 (mul_pos p.2.2 p.1.2)
  · apply Subtype.ext
    exact radOf_polar p.2.2 p.1.1 (mul_pos p.2.2 p.1.2)

def angularCap (δ : ℝ) : Set (sphere (0 : E3) 1) :=
  {u | δ ≤ (u : E3) 2}

theorem angularCap_isCompact (δ : ℝ) : IsCompact (angularCap δ) := by
  apply IsClosed.isCompact
  exact isClosed_le continuous_const ((continuous_apply 2).comp continuous_subtype_val)

theorem angularCap_subset_Splus {δ : ℝ} (hδ : 0 < δ) : angularCap δ ⊆ Splus := by
  intro u hu
  exact lt_of_lt_of_le hδ hu

theorem core_support_compact_cap (v : SliceCorrection) (hv : SliceCore v) :
    ∃ c d δ : ℝ, 0 < c ∧ c < d ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsCompact (angularCap δ) ∧ angularCap δ ⊆ Splus ∧
      ∀ r : ℝ, 0 < r → ∀ u : sphere (0 : E3) 1,
        polarR r u ∈ tsupport (sliceValue v) →
        c ≤ r ∧ r ≤ d ∧ u ∈ angularCap δ := by
  obtain ⟨c, d, δ, hc, hcd, hδ, hδ1, hb⟩ := core_support_separation v hv
  refine ⟨c, d, δ, hc, hcd, hδ, hδ1, angularCap_isCompact δ,
    angularCap_subset_Splus hδ, ?_⟩
  intro r hr u hu
  exact polar_support_bounds v hb hr u hu

end KWCReview008Completion

#print axioms KWCReview008Completion.dirOf_mem_Splus
#print axioms KWCReview008Completion.dirOf_continuous
#print axioms KWCReview008Completion.upperInverse_continuous
#print axioms KWCReview008Completion.dirOf_measurable
#print axioms KWCReview008Completion.upperInverse_measurable
#print axioms KWCReview008Completion.upperPolar_inverse
#print axioms KWCReview008Completion.upperInverse_polar
#print axioms KWCReview008Completion.angularCap_isCompact
#print axioms KWCReview008Completion.angularCap_subset_Splus
#print axioms KWCReview008Completion.core_support_compact_cap
