import WeightedAugmentedSource
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A5: transparent analytic imports separating energy solutions from Good.
The completed carrier is the closure of actual core jets in L2 of the120
Euclidean Hardy/gradient coefficients. It is the combined-coefficient form
of L2(H;R24) plus L2(H;R96), avoiding the maximum norm of an ordinary product.
The weak equation is an explicit test-integral limit along core approximants.
No completed inverse, operator extension, contraction, or regularity is proved.
-/
noncomputable section
namespace KWRegularityImports
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWTargetBoundary KWAlignedAugmentedSource KWWeightedAugmentedSource
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

abbrev Slot := Fin 2 × Fin 4 × Fin 3
abbrev JetValue := EuclideanSpace ℝ (Fin 5 × Slot)
abbrev JetL2 := Lp JetValue 2 halfSpaceMeasure

def coefficient (v:Correction) (p:Point) (i:Slot) : ℝ :=
  if i.1=0 then v.1 p i.2.1 i.2.2 else v.2 p i.2.1 i.2.2

def core (v:Correction) : Prop :=
  ContDiff ℝ (∞:WithTop ℕ∞) (correctionValue v) ∧
  HasCompactSupport (correctionValue v) ∧ tsupport (correctionValue v) ⊆ halfSpace

/-- Slot0 is the Hardy coefficient; slots1--4 are actual coordinate
derivatives of the weighted coefficient, in the frozen t,x,w,y order. -/
def energyJet (nu:ℝ) (v:Correction) (p:Point) : JetValue :=
  (WithLp.equiv 2 _).symm (fun i:Fin 5 × Slot =>
    if h:i.1.val=0 then coefficient (weightedCorrection nu v) p i.2 / p 3
    else KWStaticKWDerivatives.coordDeriv
      (fun q=>coefficient (weightedCorrection nu v) q i.2) p
      ⟨i.1.val-1,by omega⟩)

def Represents (nu:ℝ) (v:Correction) (X:JetL2) : Prop :=
  (fun p=>X p) =ᵐ[halfSpaceMeasure] energyJet nu v

theorem energyJet_hardy (nu:ℝ) (v:Correction) (p:Point) (i:Slot) :
    energyJet nu v p (0,i)=coefficient (weightedCorrection nu v) p i / p 3 := rfl

theorem energyJet_derivative (nu:ℝ) (v:Correction) (p:Point) (i:Slot) (axis:Fin 4) :
    energyJet nu v p (axis.succ,i)=KWStaticKWDerivatives.coordDeriv
      (fun q=>coefficient (weightedCorrection nu v) q i) p axis := by
  simp [energyJet]

set_option maxHeartbeats 2000000 in
/-- The120 Euclidean coefficients have exactly the target's weighted
Hardy-plus-coordinate-gradient density. No free derivative array is used. -/
theorem energyJet_norm_sq (nu:ℝ) (v:Correction) (p:Point) :
    ‖energyJet nu v p‖^2=KWTargetEnergy.density (weightedCorrection nu v) p := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  simp only [Real.norm_eq_abs,sq_abs]
  simp [energyJet,KWTargetEnergy.density,fieldDensity,coefficient,
    Fintype.sum_prod_type,Finset.sum_product,Fin.sum_univ_succ,Finset.sum_add_distrib]
  ring

def coreJets (nu:ℝ) : Set JetL2 :=
  {X | ∃v:Correction, core v ∧ Represents nu v X}

theorem energyJet_zero (nu:ℝ) (p:Point) : energyJet nu 0 p=0 := by
  have hz : weightedCorrection nu (0:Correction)=0 := by
    ext q i k <;> simp [weightedCorrection]
  have hc (i:Slot) : (fun q=>coefficient (0:Correction) q i)=(fun _:Point=>0) := by
    funext q
    simp [coefficient]
  have hd (axis:Fin 4) : KWStaticKWDerivatives.coordDeriv (fun _:Point=>(0:ℝ)) p axis=0 := by
    exact deriv_const _ _
  ext i
  simp [energyJet,hz,hc,coefficient,hd]

theorem zero_mem_coreJets (nu:ℝ) : (0:JetL2)∈coreJets nu := by
  refine ⟨0,?_,?_⟩
  · change ContDiff ℝ (∞:WithTop ℕ∞)
        (fun _:Point=>(0:KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields)) ∧ _
    refine ⟨contDiff_const,?_,?_⟩
    · change HasCompactSupport (0:Point→KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields)
      simp [HasCompactSupport,tsupport]
    · change tsupport (0:Point→KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields) ⊆ halfSpace
      simp [tsupport]
  · filter_upwards [Lp.coeFn_zero JetValue (2:ℝ≥0∞) halfSpaceMeasure] with p hp
    simpa [energyJet_zero] using hp

/-- The actual closed L2 carrier; A3 must still construct its linear
subspace structure and prove the intended operator extension on it. -/
def EnergyCarrier (nu:ℝ) := closure (coreJets nu)

instance carrier_complete (nu:ℝ) : CompleteSpace (EnergyCarrier nu) :=
  isClosed_closure.completeSpace_coe

def scalarTest (f:Point→ℝ) : Prop :=
  ContDiff ℝ (∞:WithTop ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ halfSpace

/-- Actual weighted, aligned eight-row residual of a reference core field. -/
def residual (d:Data) (nu:ℝ) (s:Amplitude) (u:Correction) : Output :=
  weightedOutput nu (coordinatePullback (alignment d s)
    (augmentedSource (approximation d s)
      (correctionPullback (Function.invFun (alignment d s)) u)))

/-- A concrete energy-limit weak equation, not an opaque Prop flag.
Integrability guards prevent totalized integrals from asserting equations
for nonintegrable test products. A1/A2 must prove equivalence with their
continuous completed operator equation; that bridge is not assumed here. -/
def WeakSolution (d:Data) (nu:ℝ) (s:Amplitude) (X:EnergyCarrier nu) : Prop :=
  ∃u:ℕ→Correction, ∃j:ℕ→JetL2,
    (∀n, core (u n) ∧ Represents nu (u n) (j n)) ∧
    Tendsto j atTop (𝓝 X.val) ∧
    ∀f:Point→ℝ, scalarTest f → ∀r:Fin 8, ∀k:Fin 3,
      (∀n, Integrable (fun p=>f p * residual d nu s (u n) p r k) halfSpaceMeasure) ∧
      Tendsto (fun n=>∫p, f p * residual d nu s (u n) p r k ∂halfSpaceMeasure)
        atTop (𝓝 0)

/-- Faithful smooth realization includes norm/core compatibility explicitly.
Its energy factor is the written multiplier bound1+nu plus the weighted
energy; it is not a boundary conclusion or uniqueness assumption. -/
def SmoothRealization (d:Data) (nu:ℝ) (s:Amplitude)
    (X:EnergyCarrier nu) (v:Correction) : Prop :=
  SmoothCorrection v ∧
  Represents nu (alignedCorrection d s v) X.val ∧
  CoreApproximable (alignedCorrection d s v) ∧
  CoreApproximable (weightedCorrection nu (alignedCorrection d s v)) ∧
  energy (alignedCorrection d s v)+weightedEnergy nu (alignedCorrection d s v)
    ≤ ENNReal.ofReal ((2+nu)*‖X.val‖)

/-- Named import: POINTWISE_ENTRY_015 and ENERGY_POINTWISE_012 for interior
regularity, with COMMON_BEND_DOMAIN_013 and CORRECTION_INTERFACE_042 §2--3
for faithful energy/core realization. This definition supplies no proof of
these analytic statements and deliberately exposes every consumed clause. -/
def REG_int (d:Data) (nu:ℝ) (s:Amplitude) : Prop :=
  ∀X:EnergyCarrier nu, WeakSolution d nu s X →
    ∃v:Correction, SmoothRealization d nu s X v ∧
      GaugeOn d s v ∧ EquationsOn d s v

/-- Named boundary import: INDEPENDENT_BENDS_021 §3, POINTWISE_ENTRY_015,
ORDINARY_TRACE_018 and END_SPEC_REVIEW_014, retaining their scalar and MW
parametrix hypotheses. All five exact target filters remain in the clause.
This import includes the loop monodromy transfer; it is not an A4 proof. -/
def REG_bd (d:Data) (nu:ℝ) (s:Amplitude) : Prop :=
  ∀X:EnergyCarrier nu, ∀v:Correction,
    WeakSolution d nu s X → SmoothRealization d nu s X v →
    GaugeOn d s v → EquationsOn d s v →
      O1 d s (addCorrection (approximation d s) v) ∧
      O2 d s (addCorrection (approximation d s) v) ∧
      K1 d s (addCorrection (approximation d s) v) ∧
      H1 d s (addCorrection (approximation d s) v) ∧
      E1 d (addCorrection (approximation d s) v)

/-- The future contraction must actually produce this weak solution and
bound. No theorem supplying this premise, or its uniqueness, is asserted. -/
def ContractionConclusion (d:Data) (nu C:ℝ) (s:Amplitude) : Prop :=
  0≤nu ∧ ValidGeometry d s ∧ ∃X:EnergyCarrier nu,
    WeakSolution d nu s X ∧ (2+nu)*‖X.val‖ ≤ C*amplitudeSize s

/-- Conditional A5 assembly only, with exactly the three named premises.
There is no uniqueness conclusion and no proof of any imported premise. -/
theorem contraction_and_regularity_implies_Good (d:Data) (nu C:ℝ) (s:Amplitude)
    (hc:ContractionConclusion d nu C s)
    (hi:REG_int d nu s) (hb:REG_bd d nu s) :
    ∃v:Correction, Good d nu C s v := by
  obtain ⟨_hnu,_hg,X,hweak,hbound⟩ := hc
  obtain ⟨v,hr,hgauge,hequations⟩ := hi X hweak
  obtain ⟨ho1,ho2,hk1,hh1,he1⟩ := hb X v hweak hr hgauge hequations
  obtain ⟨hsmooth,_hrep,hcore,hwcore,henergy⟩ := hr
  exact ⟨v,hsmooth,hcore,hwcore,
    henergy.trans (ENNReal.ofReal_le_ofReal hbound),hgauge,hequations,ho1,ho2,hk1,hh1,he1⟩

end KWRegularityImports
