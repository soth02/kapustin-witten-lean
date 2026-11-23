import A3ActualDifferenceGraph
import A3RepresentedDifferenceUniqueness

noncomputable section
namespace KWA3ActualAlignedUniqueness
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3ActualCarrier KWA3ActualCarrierLinear KWA3ActualDifferenceGraph
open KWA3CoreCoerciveUniqueness KWA3FieldFaithfulness KWWeightedAugmentedSource
open KWA3SmoothDecomposition

/-- Conditional uniqueness for actual smooth aligned fields in the original
unweighted energy ball. Neither graph membership nor static-output L2 is an
input. The actual scalar import and core coercive inequality stay explicit. -/
theorem uniform_actual_aligned_uniqueness (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) (C : ℝ) (hC : 0 ≤ C)
    (hc : CoreLowerBound d hI.smooth 0 C) :
    ∃ r : ℝ, 0 < r ∧ ∃ rho : ℝ, 0 < rho ∧
      ∀ s : Amplitude, amplitudeSize s ≤ rho →
      ∀ u v : Correction, SmoothCorrection u → SmoothCorrection v →
      energy u ≤ ENNReal.ofReal r → energy v ≤ ENNReal.ofReal r →
      (∀ p ∈ halfSpace, residual d 0 s u p = residual d 0 s v p) →
      AgreeOnHalfSpace u v := by
  obtain ⟨r,hr,ru,hru,huq⟩ :=
    KWA3RepresentedDifferenceUniqueness.uniform_represented_uniqueness d hd hI C hC hc
  obtain ⟨rd,hrd,hdiff⟩ := small_equal_residual_static_difference d hd hI.smooth
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨r,hr,min ru (min rd rg / 2),lt_min hru (div_pos (lt_min hrd hrg) (by norm_num)),?_⟩
  intro s hs u v hu hv heu hev heq
  have hsg : amplitudeSize s < min rd rg := lt_of_le_of_lt
    (hs.trans (min_le_right _ _)) (by linarith [lt_min hrd hrg])
  have hfu : FiniteEnergy u := heu.trans_lt ENNReal.ofReal_lt_top
  have hfv : FiniteEnergy v := hev.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨D,Q,hD,hQ,hunique⟩ := huq s (hs.trans (min_le_left _ _))
  have hg := (hgeom s (hsg.trans_le (min_le_right _ _))).1
  have hgraph := actual_difference_graph d hI.smooth s hg D hD Q hQ u v hu hv hfu hfv
    (fun p hp => hdiff s (hsg.trans_le (min_le_left _ _)) u v hu hv p hp (heq p hp))
  apply hunique (actualCarrier u hu hfu) (actualCarrier v hv hfv) _ _ hgraph
    u v hu hv (actualCarrier_represents u hu hfu) (actualCarrier_represents v hv hfv)
  · simpa only [max_eq_left hr.le] using actualCarrier_norm_le u hu hfu r heu
  · simpa only [max_eq_left hr.le] using actualCarrier_norm_le v hv hfv r hev

end KWA3ActualAlignedUniqueness
