import A3EndExteriorGeometry
import A3HeightSourceGlobal
import ScalarBackgroundImport

noncomputable section
namespace KWA3EndExteriorSupport
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetBentSupport
open KWTargetApproximationSpatialSupport KWTargetApproximationSupport
open KWTargetSource KWMinimumTarget KWAlignedAugmentedSource KWA3ConstantPrincipalRows
open KWA3EndExteriorGeometry Set Filter
open scoped Topology

def closedEnvelope (d : Data) : Set Point :=
  (fun q : BoundaryPoint × ℝ => extendPoint q.1 q.2) '' (window d ×ˢ Icc 0 (2*d.Y))

theorem closedEnvelope_compact (d : Data) (hd : ValidData d) : IsCompact (closedEnvelope d) := by
  apply ((window_compact d hd).prod isCompact_Icc).image
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : BoundaryPoint × ℝ => q.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous (fun q : BoundaryPoint × ℝ => q.1 1)
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous (fun q : BoundaryPoint × ℝ => q.1 2)
    exact (continuous_apply 2).comp continuous_fst
  · exact continuous_snd

theorem support_radius (d : Data) (hd : ValidData d) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ halfSpace, R < radius p →
      boundaryPoint p ∉ window d ∨ 2*d.Y < p 3 := by
  obtain ⟨B,hB⟩ := (closedEnvelope_compact d hd).exists_bound_of_continuousOn radius_continuous.continuousOn
  refine ⟨max B 0+1,by positivity,?_⟩
  intro p hp hR
  by_cases hw : boundaryPoint p ∈ window d
  · right
    by_contra hh
    have hm : p ∈ closedEnvelope d := by
      refine ⟨(boundaryPoint p,p 3),⟨hw,⟨hp.le,le_of_not_gt hh⟩⟩,?_⟩
      ext i; fin_cases i <;> rfl
    have hb := hB p hm
    have hn : 0 ≤ radius p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hn] at hb
    have hbmax := le_max_left B 0
    linarith
  · exact Or.inl hw

/-- One full physical radius, chosen before the amplitude. Equality holds
on an actual neighborhood, so derivative/source transfer is justified. -/
theorem actual_exterior (d : Data) (hd : ValidData d) (hI : KWTargetScalarImport.I0 d) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : Amplitude, ValidGeometry d s → ∀ p ∈ halfSpace,
      R < radius p →
      correctionValue (approximation d s) p = correctionValue (staticBackground d) p ∧
      (fun q => correctionValue (approximation d s) q) =ᶠ[𝓝 p]
        (fun q => correctionValue (staticBackground d) q) ∧
      physicalForcing (approximation d s) p = 0 := by
  obtain ⟨R,hR,houtside⟩ := support_radius d hd
  have hfield : ∀ s : Amplitude, ValidGeometry d s → ∀ p ∈ halfSpace, R < radius p →
      correctionValue (approximation d s) p = correctionValue (staticBackground d) p := by
    intro s hg p hp hr
    rcases houtside p hp hr with hw | hy
    · exact approximation_outside d hd s hg p hw
    · exact approximation_high d hd s p hy.le
  refine ⟨R,hR,?_⟩
  intro s hg p hp hr
  have hopen : IsOpen {q : Point | q ∈ halfSpace ∧ R < radius q} :=
    KWA3SmoothCoreTools.halfSpace_open.inter (isOpen_lt continuous_const radius_continuous)
  have hnear : (fun q => correctionValue (approximation d s) q) =ᶠ[𝓝 p]
      (fun q => correctionValue (staticBackground d) q) := by
    filter_upwards [hopen.mem_nhds ⟨hp,hr⟩] with q hq
    exact hfield s hg q hq.1 hq.2
  refine ⟨hfield s hg p hp hr,hnear,?_⟩
  have hz : approximationSource d s p = 0 := by
    rcases houtside p hp hr with hw | hy
    · exact source_outside_zero d hd hI.smooth hI.equation s hg p hp hw
    · exact source_high_zero d hd hI.smooth hI.equation s p hy
  unfold physicalForcing
  rw [augmented_zero]
  have hz' : source (approximation d s) p = 0 := hz
  simp [zeroGauge,hz',appendGauge]

end KWA3EndExteriorSupport



