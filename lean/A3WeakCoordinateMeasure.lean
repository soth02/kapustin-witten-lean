import A3PhysicalRoundtrip
import A3AlignedPullbackSmooth
import A3WeakValue
import A2ForcingTransport

/-! Actual coordinate maps preserve null sets in both directions. This is
the measure-theoretic prerequisite for transporting the completed carrier's
representatives. It is not yet the distributional chain rule. -/
noncomputable section
namespace KWA3WeakCoordinateMeasure
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetEnergy
open KWAlignedAugmentedSource KWA1Operator KWA3WeakValue
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

theorem diffeomorphism_integral (F H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (hleft : Function.LeftInverse H F) (hright : Function.RightInverse H F)
    (hFH : Set.MapsTo F halfSpace halfSpace)
    (hHH : Set.MapsTo H halfSpace halfSpace) (g : Point → ℝ≥0∞) :
    (∫⁻ p, g (F p) ∂halfSpaceMeasure) =
      ∫⁻ q, ENNReal.ofReal |(fderiv ℝ H q).det| * g q ∂halfSpaceMeasure := by
  have him : H '' halfSpace = halfSpace := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hHH hp
    · intro hq
      exact ⟨F q,hFH hq,hleft q⟩
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (show MeasurableSet halfSpace from
      (isOpen_lt continuous_const (continuous_apply 3)).measurableSet)
    (fun p (_ : p ∈ halfSpace) =>
      (hH.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt.hasFDerivWithinAt)
    hright.injective.injOn (fun p => g (F p))
  rw [him] at hh
  have hr : ∀ q, F (H q) = q := hright
  simpa only [halfSpaceMeasure,hr] using hh

theorem diffeomorphism_nonsingular (F H : Point → Point)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (hleft : Function.LeftInverse H F) (hright : Function.RightInverse H F)
    (hFH : Set.MapsTo F halfSpace halfSpace)
    (hHH : Set.MapsTo H halfSpace halfSpace) :
    Measure.QuasiMeasurePreserving F halfSpaceMeasure halfSpaceMeasure := by
  refine ⟨hF.continuous.measurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hS hzero
  rw [Measure.map_apply hF.continuous.measurable hS]
  have he := diffeomorphism_integral F H hH hleft hright hFH hHH
    (S.indicator (fun _ => (1 : ℝ≥0∞)))
  have hnull : ∀ᵐ q ∂halfSpaceMeasure, q ∉ S := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hzero
  have hz : (∫⁻ q, ENNReal.ofReal |(fderiv ℝ H q).det| *
      S.indicator (fun _ => (1 : ℝ≥0∞)) q ∂halfSpaceMeasure) = 0 := by
    calc
      _ = ∫⁻ _q, (0 : ℝ≥0∞) ∂halfSpaceMeasure := by
        apply lintegral_congr_ae
        filter_upwards [hnull] with q hq
        simp [hq]
      _ = 0 := by simp
  rw [hz] at he
  have hi : (fun p => S.indicator (fun _ => (1 : ℝ≥0∞)) (F p)) =
      (F ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    rfl
  rw [hi,lintegral_indicator_const (hS.preimage hF.continuous.measurable)] at he
  simpa using he

theorem inverse_maps_halfSpace (d : Data) (s : Amplitude) (hg : ValidGeometry d s) :
    Set.MapsTo (Function.invFun (alignment d s)) halfSpace halfSpace := by
  intro p hp
  change 0 < Function.invFun (alignment d s) p 3
  rwa [inverse_alignment_height d s hg.2.1.surjective p]

theorem alignment_nonsingular (d : Data) (s : Amplitude) (hg : ValidGeometry d s) :
    Measure.QuasiMeasurePreserving (alignment d s) halfSpaceMeasure halfSpaceMeasure :=
  diffeomorphism_nonsingular _ _ hg.2.2.2.2.1 hg.2.2.2.2.2.1
    (Function.leftInverse_invFun hg.2.1.injective)
    (Function.rightInverse_invFun hg.2.1.surjective)
    (KWA3AlignedPullbackSmooth.alignment_maps_halfSpace d s)
    (inverse_maps_halfSpace d s hg)

theorem inverse_alignment_nonsingular (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) :
    Measure.QuasiMeasurePreserving (Function.invFun (alignment d s))
      halfSpaceMeasure halfSpaceMeasure :=
  diffeomorphism_nonsingular _ _ hg.2.2.2.2.2.1 hg.2.2.2.2.1
    (Function.rightInverse_invFun hg.2.1.surjective)
    (Function.leftInverse_invFun hg.2.1.injective)
    (inverse_maps_halfSpace d s hg)
    (KWA3AlignedPullbackSmooth.alignment_maps_halfSpace d s)

/-- Equality almost everywhere of actual field values survives the
literal one-form pullback, including every Jacobian factor. -/
theorem correction_pullback_ae (F : Point → Point)
    (hF : Measure.QuasiMeasurePreserving F halfSpaceMeasure halfSpaceMeasure)
    (u v : Correction) (he : correctionValue u =ᵐ[halfSpaceMeasure] correctionValue v) :
    correctionValue (correctionPullback F u) =ᵐ[halfSpaceMeasure]
      correctionValue (correctionPullback F v) := by
  filter_upwards [hF.ae he] with p hp
  have he1 := congrArg Prod.fst hp
  have he2 := congrArg Prod.snd hp
  apply Prod.ext <;> ext i k
  · simp only [correctionPullback,correctionValue,oneFormPullback]
    simp only [correctionValue] at he1
    rw [he1]
  · simp only [correctionPullback,correctionValue,oneFormPullback]
    simp only [correctionValue] at he2
    rw [he2]

theorem inverse_correction_ae (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u v : Correction) (he : correctionValue u =ᵐ[halfSpaceMeasure] correctionValue v) :
    correctionValue (inverseCorrection d s u) =ᵐ[halfSpaceMeasure]
      correctionValue (inverseCorrection d s v) :=
  correction_pullback_ae _ (inverse_alignment_nonsingular d s hg) u v he

/-- Almost-everywhere value convergence of the actual core fields also
survives inverse one-form transport. No unjustified pointwise convergence
at images of null sets is used. This assertion is weaker than local L2
convergence and does not pass integration by parts on its own. -/
theorem inverse_correction_tendsto_ae (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : ℕ → Correction) (v : Correction)
    (ht : ∀ᵐ p ∂halfSpaceMeasure,
      Tendsto (fun n => correctionValue (u n) p) atTop (𝓝 (correctionValue v p))) :
    ∀ᵐ p ∂halfSpaceMeasure,
      Tendsto (fun n => correctionValue (inverseCorrection d s (u n)) p) atTop
        (𝓝 (correctionValue (inverseCorrection d s v) p)) := by
  filter_upwards [(inverse_alignment_nonsingular d s hg).ae ht] with p hp
  exact (KWA2AlignedQuadratic.stateMap
    (jacobian (Function.invFun (alignment d s)) p)).continuous.continuousAt.tendsto.comp hp

theorem correction_pullback_aestronglyMeasurable (F : Point → Point)
    (hFs : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hFm : Measure.QuasiMeasurePreserving F halfSpaceMeasure halfSpaceMeasure)
    (v : Correction) (hv : AEStronglyMeasurable (correctionValue v) halfSpaceMeasure) :
    AEStronglyMeasurable (correctionValue (correctionPullback F v)) halfSpaceMeasure := by
  have hJ (j i : Fin 4) : Continuous
      (fun p => (fderiv ℝ F p (coordinateVector i)) j) :=
    (continuous_apply i).comp ((continuous_apply j).comp
      (KWA1PullbackJets.jacobian_smooth F hFs).continuous)
  have hc : Continuous (fun z : Point × KWA2CoreL4.State =>
      ((fun i k => ∑ j : Fin 4,
          (fderiv ℝ F z.1 (coordinateVector i)) j * z.2.1 j k),
       (fun i k => ∑ j : Fin 4,
          (fderiv ℝ F z.1 (coordinateVector i)) j * z.2.2 j k))) := by
    apply Continuous.prodMk
    all_goals
      apply continuous_pi; intro i
      apply continuous_pi; intro k
      apply continuous_finset_sum; intro j _
      exact ((hJ j i).comp continuous_fst).mul (by fun_prop)
  exact hc.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (hv.comp_quasiMeasurePreserving hFm))

theorem inverse_correction_aestronglyMeasurable (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction)
    (hv : AEStronglyMeasurable (correctionValue v) halfSpaceMeasure) :
    AEStronglyMeasurable (correctionValue (inverseCorrection d s v)) halfSpaceMeasure :=
  correction_pullback_aestronglyMeasurable _ hg.2.2.2.2.2.1
    (inverse_alignment_nonsingular d s hg) v hv

end KWA3WeakCoordinateMeasure
