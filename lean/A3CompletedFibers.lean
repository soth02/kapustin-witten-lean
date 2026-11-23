import A3GraphContraction
import A3LocalOutput
import A2EnergyL4

noncomputable section
namespace KWA3CompletedFibers
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWCoreEnergyFinite KWA3EnergyCarrier KWA3OutputL2
open KWA2CoreSobolev KWA2CoreL4 KWA2EnergyL4 KWA3CompletedDifference
open KWA2QuadraticCoefficients KWWeightedAugmentedSource
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Finite bilinear coefficients preserve the pointwise limits extracted
from actual L4 inputs and L2 outputs. No spatial uniform bound is used. -/
theorem diagonal_fiber_limit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Point → E →L[ℝ] E →L[ℝ] F)
    (U : ℕ → Lp E 4 halfSpaceMeasure) (V : ℕ → Lp F 2 halfSpaceMeasure)
    (u : Lp E 4 halfSpaceMeasure) (v : Lp F 2 halfSpaceMeasure)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v))
    (hrep : ∀ n, (fun p => V n p) =ᵐ[halfSpaceMeasure]
      (fun p => A p (U n p) (U n p))) :
    (fun p => v p) =ᵐ[halfSpaceMeasure] (fun p => A p (u p) (u p)) := by
  obtain ⟨a,ha,hua⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨b,hb,hvb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hall := ae_all_iff.mpr hrep
  filter_upwards [hua,hvb,hall] with p hp hq hr
  have hc : Continuous (fun x : E => A p x x) :=
    (A p).continuous.clm_apply continuous_id
  have ht := hc.continuousAt.tendsto.comp (hp.comp hb.tendsto_atTop)
  have he : (fun n => A p (U (a (b n)) p) (U (a (b n)) p)) =
      (fun n => V (a (b n)) p) := funext (fun n => (hr (a (b n))).symm)
  change Tendsto (fun n => A p (U (a (b n)) p) (U (a (b n)) p))
    atTop (𝓝 (A p (u p) (u p))) at ht
  rw [he] at ht
  exact tendsto_nhds_unique hq ht

/-- The actual core restriction determines the difference fiber on every
element of the original completed carrier, at every real weight. -/
theorem difference_represents (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D) (X : EnergyCarrier nu) :
    (fun p => D X p) =ᵐ[halfSpaceMeasure]
      (fun p => outputCoefficients d s nu p (X.val p)) := by
  obtain ⟨u,hu,ht⟩ := core_sequence nu X
  apply KWA3LocalOutput.fiber_graph_limit (outputCoefficients d s nu)
    (fun n => (coreElement nu (u n) (hu n)).val)
    (fun n => D (coreElement nu (u n) (hu n))) X.val (D X)
    ((carrierInclusion nu).continuous.continuousAt.tendsto.comp ht)
    (D.continuous.continuousAt.tendsto.comp ht)
  intro n
  filter_upwards [hD (u n) (hu n),coreRepresentative_represents nu (u n) (hu n),
    ae_restrict_mem (isOpen_lt continuous_const (continuous_apply 3)).measurableSet]
    with p hd hx hp
  rw [hd]
  change _ = outputCoefficients d s nu p (coreRepresentative nu (u n) (hu n) p)
  rw [hx,KWA1ActualCoefficients.weighted_coefficient_expansion d s hg nu (u n) (hu n) p hp]
  rfl

/-- Only the diagonal of the actual quadratic extension is needed; this
does not infer equality of nonsymmetric bilinear maps from their diagonals. -/
theorem quadratic_represents (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q) (X : EnergyCarrier nu) :
    (fun p => Q X X p) =ᵐ[halfSpaceMeasure]
      (fun p => pack (weightedCoefficient d s nu p
        (weightedValueMap nu X p) (weightedValueMap nu X p))) := by
  obtain ⟨u,hu,ht⟩ := core_sequence nu X
  let A := fun p => (ContinuousLinearMap.compL ℝ _ _ _ packMap).comp
    (weightedCoefficient d s nu p)
  have hdiag : ∀ p x y, A p x y = pack (weightedCoefficient d s nu p x y) := by
    intros; rfl
  apply diagonal_fiber_limit A
    (fun n => weightedValueMap nu (coreElement nu (u n) (hu n)))
    (fun n => Q (coreElement nu (u n) (hu n)) (coreElement nu (u n) (hu n)))
    (weightedValueMap nu X) (Q X X)
    ((weightedValueMap nu).continuous.continuousAt.tendsto.comp ht)
    (KWA2QuadraticContinuity.diagonal_tendsto Q _ X ht)
  intro n
  filter_upwards [hQ (u n) (hu n),weightedValueMap_represents nu (u n) (hu n),
    ae_restrict_mem (isOpen_lt continuous_const (continuous_apply 3)).measurableSet]
    with p hq hx hp
  rw [hq,hdiag,hx,weighted_coefficient_core d s nu (u n) hg p hp]

end KWA3CompletedFibers
