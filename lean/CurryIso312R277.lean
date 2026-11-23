import Seamm272
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# STATIC-SZA-CURRYISO-Lean (job static-sza-curryiso-lean-292)

Discharges the named Prop `KWSeamm280.CurryIso` (Seamm280.lean:57-61, imported, not restated).

* `KWCurryIso292.sliceLp F t`: the class of the slice `x ↦ F (t, x)` in `Lp E 2 μ` (`0` when the
  slice is not in `L²`, which happens only on a null set of `t`).
* `KWCurryIso292.stronglyMeasurable_sliceLp`: `t ↦ sliceLp F t` is strongly measurable; route:
  `Lp E 2 μ` is second countable (`MeasureTheory.Lp.SecondCountableTopology`), every open set is a
  countable union of balls, and `t ↦ dist (sliceLp F t) c` is measurable by Tonelli measurability.
* `KWCurryIso292.eLpNorm_sliceLp`: Tonelli (`lintegral_prod`) gives the isometry.
* `KWCurryIso292.curry`: the linear isometry; `curry_fibre`: its a.e. fibre law.
* `KWCurryIso292.curryIso_of`: `CurryIso μ E` for countably generated `X`, sigma-finite `μ`,
  second-countable `E`; `curryIso_muX`: the consumer instance; `seamm_muX`: `J` unconditional.
-/

set_option autoImplicit false

noncomputable section

namespace KWCurryIso292

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slice `x ↦ F (t, x)` of (the canonical representative of) `F`. -/
noncomputable def slice (F : Lp E 2 ((volume : Measure ℝ).prod μ)) (t : ℝ) : X → E :=
  fun x => (F : ℝ × X → E) (t, x)

theorem slice_sm (F : Lp E 2 ((volume : Measure ℝ).prod μ)) (t : ℝ) :
    StronglyMeasurable (slice F t) :=
  (Lp.stronglyMeasurable F).comp_measurable measurable_prodMk_left

/-- Tonelli measurability of slice `L²` norms. -/
theorem measurable_eLpNorm_slice [SFinite μ] {φ : ℝ × X → E} (hφ : StronglyMeasurable φ) :
    Measurable fun t => eLpNorm (fun x => φ (t, x)) 2 μ := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  exact (Measurable.lintegral_prod_right' (hφ.enorm.pow_const _)).pow_const _

open Classical in
/-- The slice class in `Lp E 2 μ` (junk value `0` off `L²`). -/
noncomputable def sliceLp (F : Lp E 2 ((volume : Measure ℝ).prod μ)) (t : ℝ) : Lp E 2 μ :=
  if h : MemLp (slice F t) 2 μ then h.toLp _ else 0

theorem sliceLp_eq (F : Lp E 2 ((volume : Measure ℝ).prod μ)) {t : ℝ}
    (h : MemLp (slice F t) 2 μ) : sliceLp F t = h.toLp _ := by
  unfold sliceLp; exact dif_pos h

theorem ae_memLp_slice [SFinite μ] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), MemLp (slice F t) 2 μ := by
  have hi : Integrable (fun z => ‖(F : ℝ × X → E) z‖ ^ 2) ((volume : Measure ℝ).prod μ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  filter_upwards [hi.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq_norm (slice_sm F t).aestronglyMeasurable).2 ht

/-- Fibre law for `sliceLp`. -/
theorem sliceLp_fibre [SFinite μ] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), (sliceLp F t : X → E) =ᵐ[μ] slice F t := by
  filter_upwards [ae_memLp_slice F] with t ht
  rw [sliceLp_eq F ht]
  exact ht.coeFn_toLp

open Classical in
theorem measurable_dist_sliceLp [SFinite μ] (F : Lp E 2 ((volume : Measure ℝ).prod μ))
    (c : Lp E 2 μ) : Measurable fun t => dist (sliceLp F t) c := by
  have hS : MeasurableSet {t : ℝ | MemLp (slice F t) 2 μ} := by
    have : {t : ℝ | MemLp (slice F t) 2 μ} =
        (fun t => eLpNorm (slice F t) 2 μ) ⁻¹' Set.Iio ∞ := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨(slice_sm F t).aestronglyMeasurable, h⟩⟩
    rw [this]
    exact measurable_eLpNorm_slice (Lp.stronglyMeasurable F) measurableSet_Iio
  have h1 : Measurable fun t =>
      (eLpNorm (fun x => (F : ℝ × X → E) (t, x) - (c : X → E) x) 2 μ).toReal :=
    (measurable_eLpNorm_slice ((Lp.stronglyMeasurable F).sub
      ((Lp.stronglyMeasurable c).comp_measurable measurable_snd))).ennreal_toReal
  have heq : (fun t => dist (sliceLp F t) c) = Set.piecewise {t : ℝ | MemLp (slice F t) 2 μ}
      (fun t => (eLpNorm (fun x => (F : ℝ × X → E) (t, x) - (c : X → E) x) 2 μ).toReal)
      (fun _ => dist (0 : Lp E 2 μ) c) := by
    funext t
    by_cases h : MemLp (slice F t) 2 μ
    · rw [Set.piecewise, if_pos (show t ∈ {t : ℝ | MemLp (slice F t) 2 μ} from h),
        sliceLp_eq F h, Lp.dist_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (h.coeFn_toLp.sub EventuallyEq.rfl))
    · rw [Set.piecewise, if_neg (show t ∉ {t : ℝ | MemLp (slice F t) 2 μ} from h), sliceLp,
        dif_neg h]
  rw [heq]
  exact h1.piecewise hS measurable_const

theorem stronglyMeasurable_sliceLp [MeasurableSpace.CountablyGenerated X] [SFinite μ]
    [SecondCountableTopology E] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    StronglyMeasurable (sliceLp F) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : MeasureTheory.IsSeparable μ := inferInstance
  haveI : SeparableSpace E := inferInstance
  haveI : SecondCountableTopology (Lp E 2 μ) := MeasureTheory.Lp.SecondCountableTopology
  letI : MeasurableSpace (Lp E 2 μ) := borel _
  haveI : BorelSpace (Lp E 2 μ) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  refine measurable_of_isOpen fun s hs => ?_
  obtain ⟨T, hTc, hTS, hTU⟩ := isOpen_sUnion_countable
    {b : Set (Lp E 2 μ) | ∃ c r, b = Metric.ball c r ∧ b ⊆ s}
    (by rintro _ ⟨c, r, rfl, -⟩; exact Metric.isOpen_ball)
  have hs' : s = ⋃₀ {b : Set (Lp E 2 μ) | ∃ c r, b = Metric.ball c r ∧ b ⊆ s} := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs y hy
      exact ⟨_, ⟨y, r, rfl, hrs⟩, Metric.mem_ball_self hr⟩
    · rintro ⟨b, ⟨c, r, rfl, hb⟩, hy⟩
      exact hb hy
  rw [hs', ← hTU, Set.preimage_sUnion]
  refine MeasurableSet.biUnion hTc fun b hb => ?_
  obtain ⟨c, r, rfl, -⟩ := hTS hb
  exact measurable_dist_sliceLp F c measurableSet_Iio

/-- Tonelli: the slice map preserves the `L²` norm. -/
theorem eLpNorm_sliceLp [SFinite μ] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    eLpNorm (sliceLp F) 2 (volume : Measure ℝ) = eLpNorm F 2 ((volume : Measure ℝ).prod μ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [lintegral_prod _ ((Lp.stronglyMeasurable F).enorm.pow_const _).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_memLp_slice F] with t ht
  rw [sliceLp_eq F ht, Lp.enorm_def, eLpNorm_congr_ae ht.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.rpow_mul]
  norm_num
  rfl

theorem memLp_sliceLp [MeasurableSpace.CountablyGenerated X] [SFinite μ]
    [SecondCountableTopology E] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    MemLp (sliceLp F) 2 (volume : Measure ℝ) :=
  ⟨(stronglyMeasurable_sliceLp F).aestronglyMeasurable, by
    rw [eLpNorm_sliceLp]; exact Lp.eLpNorm_lt_top F⟩

theorem sliceLp_add [SFinite μ] (F G : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), sliceLp (F + G) t = sliceLp F t + sliceLp G t := by
  have hadd := Measure.ae_ae_of_ae_prod (Lp.coeFn_add F G)
  filter_upwards [sliceLp_fibre F, sliceLp_fibre G, sliceLp_fibre (F + G), hadd]
    with t hF hG hFG ht
  apply Lp.ext
  filter_upwards [hF, hG, hFG, ht, Lp.coeFn_add (sliceLp F t) (sliceLp G t)]
    with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3]
  exact h4

theorem sliceLp_smul [SFinite μ] (a : ℝ) (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), sliceLp (a • F) t = a • sliceLp F t := by
  have hsm := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul a F)
  filter_upwards [sliceLp_fibre F, sliceLp_fibre (a • F), hsm] with t hF hFa ht
  apply Lp.ext
  filter_upwards [hF, hFa, ht, Lp.coeFn_smul a (sliceLp F t)] with x h1 h2 h3 h4
  rw [h4, Pi.smul_apply, h1, h2]
  exact h3

/-- The `L²` currying linear isometry `L²(ℝ × X; E) → L²(ℝ; L²(X; E))`. -/
noncomputable def curry [MeasurableSpace.CountablyGenerated X] [SFinite μ]
    [SecondCountableTopology E] :
    Lp E 2 ((volume : Measure ℝ).prod μ) →ₗᵢ[ℝ] Lp (Lp E 2 μ) 2 (volume : Measure ℝ) where
  toFun F := (memLp_sliceLp F).toLp (sliceLp F)
  map_add' F G := by
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (sliceLp_add F G)
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (sliceLp_smul a F)
  norm_map' F := by
    change ‖(memLp_sliceLp F).toLp (sliceLp F)‖ = ‖F‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_sliceLp F).coeFn_toLp, eLpNorm_sliceLp]

theorem curry_apply [MeasurableSpace.CountablyGenerated X] [SFinite μ]
    [SecondCountableTopology E] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    curry F = (memLp_sliceLp F).toLp (sliceLp F) := rfl

/-- The a.e. fibre law of `curry`. -/
theorem curry_fibre [MeasurableSpace.CountablyGenerated X] [SFinite μ]
    [SecondCountableTopology E] (F : Lp E 2 ((volume : Measure ℝ).prod μ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (((curry F : ℝ → Lp E 2 μ) t : Lp E 2 μ) : X → E) =ᵐ[μ] fun x => (F : ℝ × X → E) (t, x) := by
  filter_upwards [(memLp_sliceLp F).coeFn_toLp, sliceLp_fibre F] with t h1 h2
  rw [curry_apply, h1]
  exact h2

/-- `CurryIso μ E` (Seamm280.lean:57-61) for countably generated `X`, sigma-finite `μ` and
second-countable `E` (e.g. finite-dimensional). -/
theorem curryIso_of [MeasurableSpace.CountablyGenerated X] [SigmaFinite μ]
    [SecondCountableTopology E] : KWSeamm280.CurryIso μ E :=
  ⟨curry, curry_fibre⟩

/-- The consumer instance: `CurryIso muX OutputValue`. -/
theorem curryIso_muX : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue :=
  curryIso_of

/-- SEAMM unconditional: `KWSeamm280.seamm_of_curry curryIso_muX`. -/
theorem seamm_muX :
    ∃ J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
        (((J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
            Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) :
            KWSeamm280.X3 → KWA3OutputL2.OutputValue) =ᵐ[KWSeamm280.muX]
          fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x)) :=
  KWSeamm280.seamm_of_curry curryIso_muX

end KWCurryIso292
