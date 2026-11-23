import A3StaticCore
import A3CoreLinear

/-! Linearity and representative consistency of the actual static core
output. These are identities of genuine L2 classes, retaining all weighted
first-order rows; no completed static operator is postulated. -/
noncomputable section
namespace KWA3StaticCoreLinear
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWCoreEnergyFinite KWA2CoreSobolev KWA3CoreLinear
open KWA1IntegralWeight KWA1Operator KWWeightedAugmentedSource
open KWA1JetCoefficients KWA3OutputL2 KWA3StaticCore MeasureTheory Filter Set
open scoped ContDiff

theorem core_zero : Core (0:Correction) := by
  refine ⟨?_,?_,?_⟩
  · change ContDiff ℝ (∞:WithTop ℕ∞) (fun _p:Point => (0:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields))
    exact contDiff_const
  · change HasCompactSupport (fun _p:Point => (0:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields))
    exact HasCompactSupport.zero
  · change tsupport (fun _p:Point => (0:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields))⊆halfSpace
    have he : Function.support (fun _p:Point => (0:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields))=∅ := by
      ext p
      simp [Function.support]
    rw [tsupport,he,closure_empty]
    exact empty_subset _

theorem staticCoreOutput_add (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u v:Correction) (hu:Core u) (hv:Core v) :
    staticCoreOutput d hs nu (u+v) (core_add u v hu hv)=
      staticCoreOutput d hs nu u hu+staticCoreOutput d hs nu v hv := by
  ext1
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [staticCoreOutput_represents d hs nu (u+v) (core_add u v hu hv),
    staticCoreOutput_represents d hs nu u hu,staticCoreOutput_represents d hs nu v hv,
    Lp.coeFn_add (staticCoreOutput d hs nu u hu) (staticCoreOutput d hs nu v hv),
    self_mem_ae_restrict hH] with p huv hu' hv' hadd hp
  rw [huv,hadd,Pi.add_apply,hu',hv']
  rw [weighted_static_expansion d nu (u+v) (core_add u v hu hv) p hp,
    weighted_static_expansion d nu u hu p hp,weighted_static_expansion d nu v hv p hp,
    energyJet_add nu u v hu hv p]
  change packMap ((conjugatedCoefficients nu (staticCoefficients d) p)
      (energyJet nu u p+energyJet nu v p))=
    packMap ((conjugatedCoefficients nu (staticCoefficients d) p) (energyJet nu u p))+
      packMap ((conjugatedCoefficients nu (staticCoefficients d) p) (energyJet nu v p))
  simp only [map_add]

theorem staticCoreOutput_smul (d:Data) (hs:ScalarSmooth d) (nu c:ℝ)
    (u:Correction) (hu:Core u) :
    staticCoreOutput d hs nu (c • u) (core_smul c u hu)=c • staticCoreOutput d hs nu u hu := by
  ext1
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [staticCoreOutput_represents d hs nu (c • u) (core_smul c u hu),
    staticCoreOutput_represents d hs nu u hu,
    Lp.coeFn_smul c (staticCoreOutput d hs nu u hu),self_mem_ae_restrict hH]
      with p hcu hu' hsmul hp
  rw [hcu,hsmul,Pi.smul_apply,hu']
  rw [weighted_static_expansion d nu (c • u) (core_smul c u hu) p hp,
    weighted_static_expansion d nu u hu p hp,energyJet_smul nu c u hu p]
  change packMap ((conjugatedCoefficients nu (staticCoefficients d) p) (c • energyJet nu u p))=
    c • packMap ((conjugatedCoefficients nu (staticCoefficients d) p) (energyJet nu u p))
  simp only [map_smul]

theorem staticCoreOutput_zero (d:Data) (hs:ScalarSmooth d) (nu:ℝ) :
    staticCoreOutput d hs nu 0 core_zero=0 := by
  simpa only [zero_smul] using staticCoreOutput_smul d hs nu 0 0 core_zero

/-- Equality of the actual weighted energy-jet representatives forces
equality of their actual static output classes. This is a finite-fiber
almost-everywhere argument, not a global operator-norm estimate. -/
theorem staticCoreOutput_eq_of_representative_eq (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u v:Correction) (hu:Core u) (hv:Core v)
    (he:coreRepresentative nu u hu=coreRepresentative nu v hv) :
    staticCoreOutput d hs nu u hu=staticCoreOutput d hs nu v hv := by
  ext1
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [staticCoreOutput_represents d hs nu u hu,
    staticCoreOutput_represents d hs nu v hv,coreRepresentative_represents nu u hu,
    coreRepresentative_represents nu v hv,self_mem_ae_restrict hH]
      with p hu' hv' hju hjv hp
  have hj := congrArg (fun X:JetL2 => X p) he
  dsimp only at hj
  rw [hju,hjv] at hj
  rw [hu',hv',weighted_static_expansion d nu u hu p hp,
    weighted_static_expansion d nu v hv p hp,hj]

end KWA3StaticCoreLinear
