import A3OrdinaryTraceAssembly
import A3OrdinaryFiniteCoverWeak
import A3DirectGood
import A3MinimumTargetAssembly

/-! The original Good predicate for the actual small weak branch. There is
no boundary-result premise: finite localization and all five filters are
proved on the same representative. The analytic interfaces are explicit. -/
set_option autoImplicit false
noncomputable section
namespace KWA3BranchGood
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWAlignedAugmentedSource KWA3InteriorRegularityAssembly
open KWA3QuantitativeLocalC0 KWA3PhysicalWeakField KWA3EndStaticCoefficient
open KWA3LinearHolder KWA3HolderSpace KWA3InitialHolderData KWA3RotationPhysical
open KWA3GaugeActualFirstJets KWA3OrdinaryCalculusImport KWA3MinimumTargetAssembly
open KWA3OrdinaryFiniteCover KWA3OrdinaryTraceAssembly KWA3DirectGood Set

/-- Smoothing is required only below a uniform positive amplitude radius,
for the actual interior entry of the actual completed carrier. -/
def SmallInteriorSmoothing (d : Data) (nu : ℝ) (hnu : 0≤nu) : Prop :=
  ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
    LocalEllipticSmoothing d s nu hnu

theorem branch_good_from_named_inputs (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0<nu) (hnu4 : nu<1/4) (hb1 : 1<beta) (hb2 : beta<2)
    (hgap : 3/2+nu<beta) (hC0 : ClassicalLocalC0)
    (hgradient : ScaledScalarGradient d) (hlinear : ClassicalLinearHolder)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : SmallInteriorSmoothing d nu hnu.le) (hORD : OrdinaryCalculus nu) :
    BranchGoodAt d nu := by
  intro E hE
  obtain ⟨re,hre,hentry⟩ := small_weak_initial_holder_all_compact d hd beta nu hI
    hnu hb1 hb2 hgap E hE hC0 hgradient hlinear
  obtain ⟨ro,hro,hordinary⟩ := small_initial_holder_to_ordinary_trace d hd beta nu hI
    hnu hnu4 hb1 hb2 hgap hSch hORD
  obtain ⟨rg,hrg,hgood⟩ := small_actual_good_of_same_representative d hd hI.base
  obtain ⟨rs,hrs,hsmooth⟩ := hsm
  refine ⟨min re (min ro (min rg rs)),lt_min hre (lt_min hro (lt_min hrg hrs)),?_⟩
  intro s hs X hX hnorm
  have hh : amplitudeSize s<re ∧ amplitudeSize s<ro ∧ amplitudeSize s<rg ∧
      amplitudeSize s<rs := by simpa only [lt_min_iff] using hs
  obtain ⟨v,hreal,hrep,hgauge,heq,hO1,hK1,hE1,hholder⟩ :=
    hentry s hh.1 (hsmooth s hh.2.2.2) X hX hnorm
  have hEfinite : FiniteEnergy (alignedCorrection d s v) := by
    calc
      energy (alignedCorrection d s v) ≤ energy (alignedCorrection d s v)+
          weightedEnergy nu (alignedCorrection d s v) := le_self_add
      _ ≤ ENNReal.ofReal ((2+nu)*‖X.val‖) := hreal.2.2.2.2
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsolve : EqOn (augmentedSource (approximation d s) v) 0 halfSpace := by
    intro p hp
    exact (augmented_zero_iff (approximation d s) v p).mpr ⟨heq p hp,hgauge p hp⟩
  have hstart : ∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
      ∃eta : ℝ,0<eta ∧ eta≤1 ∧ WeightedHolderOn (heightWindow K eta)
        (nu-1) (1/3) (correctionValue (normalizeCorrection d s v)) := by
    intro K hK hKO
    obtain ⟨eta,heta,he1,_hv,hn⟩ := hholder K hK hKO
    exact ⟨eta,heta,he1,hn⟩
  have htrace := hordinary s hh.2.1 v hreal.1 hEfinite hsolve hstart
  exact ⟨v,(hgood s hh.2.2.1 nu E hnu.le hE X v hreal hrep hnorm
    hgauge heq hO1 hK1 hE1 htrace).2⟩

end KWA3BranchGood
