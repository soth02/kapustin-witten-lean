/-
Packet 070 helper lane B: the COLLAR clause of `KWPole066.D1Spec066`.

The actual core slices have compact support inside the open upper half space
`spatialH = {z | 0 < z 2}`.  Hence each field vanishes on a whole height collar
`{z | z 2 < ε}`, and the meridian trace point `fun i => r * meridian070 h i` has
height `r * h`, so the complexified trace profile is identically zero for all
small positive `h`.  No selected-mode hypothesis is used anywhere in this lane.
-/
import ActualTraceData070

set_option autoImplicit false

noncomputable section

namespace KWTraceCollar070

open KWActual070 KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports
open Set
open scoped ContDiff

/-! ## Step 1: a height collar on which one core field vanishes -/

/-- A core slice vanishes on a whole open height collar at the boundary plane.
Only the compact-support and support-location clauses of `SliceCore` are used. -/
theorem exists_height_collar070 (v : SliceCorrection) (hv : SliceCore v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : SpatialPoint, z 2 < ε → sliceValue v z = 0 := by
  have hK : IsCompact (tsupport (sliceValue v)) := hv.2.1
  have hsub : tsupport (sliceValue v) ⊆ spatialH := hv.2.2
  have hgt : ∀ b ∈ tsupport (sliceValue v), (0 : ℝ) < b 2 := by
    intro b hb
    have hb' := hsub hb
    simpa [spatialH] using hb'
  obtain ⟨ε, hε, hlow⟩ :=
    hK.exists_forall_le' ((continuous_apply (2 : Fin 3)).continuousOn) hgt
  refine ⟨ε, hε, fun z hz => ?_⟩
  refine Function.nmem_support.mp (fun hmem => ?_)
  have hmemT : z ∈ tsupport (sliceValue v) := subset_tsupport (sliceValue v) hmem
  exact absurd (hlow z hmemT) (not_le.mpr hz)

/-! ## Step 2: from the vanishing of the pair to the vanishing of every slot -/

/-- If the packed value of a core slice vanishes at a point then every one of the
24 literal slot coefficients vanishes there. -/
theorem sliceCoefficient_eq_zero070 (v : SliceCorrection) (z : SpatialPoint)
    (h : sliceValue v z = 0) (s : Slot) : sliceCoefficient v z s = 0 := by
  have h1 : v.1 z = 0 := congrArg Prod.fst h
  have h2 : v.2 z = 0 := congrArg Prod.snd h
  by_cases hs : s.1 = 0
  · simp [sliceCoefficient, hs, h1]
  · simp [sliceCoefficient, hs, h2]

/-! ## Steps 3 and 4: the common collar and the meridian trace -/

/-- **Clause 2 of `KWPole066.D1Spec066` for the actual trace.**  There is a positive
cutoff `δ < 1` below which the actual complexified meridian trace profile vanishes
identically.  Both core fields are handled by taking the minimum of their two
individual collars; no common cutoff and no nonempty support is assumed. -/
theorem traceProfile070_collar
    (vR vI : KWA3StaticSlices.SliceCorrection)
    (hR : KWA3SliceCore.SliceCore vR) (hI : KWA3SliceCore.SliceCore vI)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) δ, KWActual070.traceProfile070 vR vI r h = 0 := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  obtain ⟨εR, hεR, hzR⟩ := exists_height_collar070 vR hR
  obtain ⟨εI, hεI, hzI⟩ := exists_height_collar070 vI hI
  have hεpos : 0 < min εR εI := lt_min hεR hεI
  refine ⟨min (1 / 2) (min εR εI / r), lt_min (by norm_num) (div_pos hεpos hr),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro h hh
  obtain ⟨hh0, hh1⟩ := hh
  have hlt : h < min εR εI / r := lt_of_lt_of_le hh1 (min_le_right _ _)
  have hrh : r * h < min εR εI := by
    have hcan : r * (min εR εI / r) = min εR εI := by field_simp
    calc r * h < r * (min εR εI / r) := (mul_lt_mul_left hr).mpr hlt
      _ = min εR εI := hcan
  have key : ∀ (v : SliceCorrection) (εv : ℝ),
      (∀ z : SpatialPoint, z 2 < εv → sliceValue v z = 0) → r * h < εv →
      sliceValue v (fun i => r * meridian070 h i) = 0 := by
    intro v εv hv hlt2
    refine hv _ ?_
    simpa using hlt2
  have hRz := key vR εR hzR (lt_of_lt_of_le hrh (min_le_left _ _))
  have hIz := key vI εI hzI (lt_of_lt_of_le hrh (min_le_right _ _))
  funext j
  simp [traceProfile070, X070, complexAt070,
    sliceCoefficient_eq_zero070 vR _ hRz, sliceCoefficient_eq_zero070 vI _ hIz]

end KWTraceCollar070
