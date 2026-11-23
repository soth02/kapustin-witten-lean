import A3ActualSourceHolderTransportAlgebra

/-! Holder transport of the actual chart residual to the literal physical
normalized residual. Chart-source Holder membership remains an explicit
intermediate input; it is not silently inferred from scalar existence. -/
set_option autoImplicit false
noncomputable section
namespace KWA3ActualSourceHolderTransport
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWAlignedAugmentedSource KWA4FrameExtraction
open KWA3GaugeActualFirstJets KWA3TransportedOrdinaryAlgebra
open KWA3RotationPhysical KWA3RotationAction KWA3RotationSmooth
open KWA3ActualSourceHolderPolynomial KWA3ActualSourceHolderTransportAlgebra
open KWA3ActualBackgroundHolderGeometry KWA3ActualBackgroundHolderInverse
open KWA3HolderSpace KWA3InitialHolderData KWActualSourceDifference Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem physical_source_coefficients_holder (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (ho : K⊆physicalOrdinary d s) (eta : ℝ) (he : eta≤1)
    (gamma : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1) :
    WeightedHolderOn (heightWindow K eta) 0 gamma (physicalSourceCoefficients d s) := by
  let U : Set Point := {p | boundaryPoint p∈physicalOrdinary d s}
  have hU : IsOpen U := (physicalOrdinary_open d s hg).preimage boundaryPoint_smooth.continuous
  have hQ := KWTargetFrameSmoothness.frame_smooth d hd s (fun q=>(hg.2.2.2.2.2.2 q).2)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (chartPoint d s) :=
    (inverseBoundary_smooth d s hg).comp boundaryPoint_smooth
  have hsR := (transpose_contDiffOn _ _ ((physical_rotation_smooth d s hg hQ).of_le (by simp))).comp
    (boundaryPoint_smooth.of_le (by simp)).contDiffOn (fun _ hp=>hp)
  have hpair : ContDiffOn ℝ 1 (physicalSourceCoefficients d s) U :=
    ((hQ.comp hc).of_le (by simp)).contDiffOn.prodMk hsR
  exact compact_coefficient_holder U (closedHeightWindow K) (heightWindow K eta)
    (physicalSourceCoefficients d s) hU (closedHeightWindow_compact K hK)
    (fun _ hp=>ho hp.1) hpair (heightWindow_subset_closed K eta he)
    (heightWindow_height K eta he) gamma hgamma hg1

theorem source_transport_holder (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (ho : K⊆physicalOrdinary d s) (eta : ℝ) (he : eta≤1)
    (a gamma : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1) (f : Point → Source7)
    (hf : WeightedHolderOn (heightWindow ((inverseBoundary d s) '' K) eta) a gamma f) :
    WeightedHolderOn (heightWindow K eta) a gamma
      (fun p=>sourceTransport (physicalSourceCoefficients d s p)
        (f (Function.invFun (collarMap d s) p))) := by
  have hΩ := heightWindow_height K eta he
  have hcomp := inverse_collar_holder d s hg K hK eta he a gamma hgamma f hf
  have hc := physical_source_coefficients_holder d hd s hg K hK ho eta he gamma hgamma hg1
  have hp := weightedHolder_prod hc (holder_normalized hcomp)
  have hm := holder_comp_of_contDiff hΩ hp
    (fun x : (Rot × Rot) × Source7 => sourceTransport x.1 x.2) sourceTransport_smooth
  apply holder_of_normalized
  apply weightedHolder_congr (hf := hm)
  intro p _
  exact sourceTransport_smul _ _ _

/-- The geometry/source radius precedes every compact physical ordinary
window and every sufficiently low height. All eight literal output rows are
retained, with chart Holder membership the sole source-estimate premise. -/
theorem small_actual_transported_source_holder (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
      ∀eta : ℝ,eta≤1 → eta≤d.Y → ∀a gamma : ℝ,0<gamma → gamma≤1 →
      WeightedHolderOn (heightWindow ((inverseBoundary d s) '' K) eta) a gamma
        (actualFrameSource d s) →
      WeightedHolderOn (heightWindow K eta) a gamma
        (transportedResidual d s (approximation d s)) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rs,hrs,hsource⟩ := small_physical_source_identity d hd hs
  refine ⟨min rg rs,lt_min hrg hrs,?_⟩
  intro s hsmall K hK ho eta he hY a gamma hgamma hg1 hf
  have hgs := (hg s (hsmall.trans_le (min_le_left _ _))).1
  have ht := source_transport_holder d hd s hgs K hK ho eta he a gamma hgamma hg1 _ hf
  apply weightedHolder_congr (hf := ht)
  intro p hp
  exact (hsource s (hsmall.trans_le (min_le_right _ _)) hgs p hp.2.1
    (hp.2.2.trans_le hY)).symm

end KWA3ActualSourceHolderTransport
