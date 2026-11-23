import A3WeightNormalization
import A3StaticGraph

/-! Exact shear between closures of the two actual compact-core graphs.
No everywhere-defined forward energy operator is asserted. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KWA3WeightGraph
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWRegularityImports
open KWA2CoreSobolev KWA2WeightedCore KWCoreEnergyFinite KWA3EnergyCarrier
open KWA3NormalizedCore KWA3CoreWeightCoercivity KWA3WeightNormalization
open KWA3OutputL2 KWA3StaticCore KWA3StaticGraph
open MeasureTheory Set Filter
open scoped Topology

theorem static_core_conjugation (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u:Correction) (hu:Core u) :
    staticCoreOutput d hs nu u hu=
      staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu)+
        weightPerturbation nu (KWA3WeightNormalization.normalize nu (coreElement nu u hu)) := by
  apply Lp.ext
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [staticCoreOutput_represents d hs nu u hu,
    staticCoreOutput_represents d hs 0 (weightedCorrection nu u) (core_weighted nu u hu),
    weight_perturbation_represents nu (KWA3WeightNormalization.normalize nu (coreElement nu u hu)),
    coreRepresentative_represents nu u hu,
    Lp.coeFn_add (staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu))
      (weightPerturbation nu (KWA3WeightNormalization.normalize nu (coreElement nu u hu))),
    ae_restrict_mem hH] with p hn h0 hP hj hadd hp
  rw [hn,hadd,Pi.add_apply,h0,hP]
  change pack (weightedOutput nu (KWA1Operator.staticLinear d u) p)=
    pack (weightedOutput 0 (KWA1Operator.staticLinear d (weightedCorrection nu u)) p)+
      (nu/(1+p 3)) • pack (heightOutput (coreRepresentative nu u hu p))
  rw [hj,actual_conjugation d nu u hu p hp]
  have hpack_add (a b:Value) : pack (a+b)=pack a+pack b := rfl
  have hpack_smul (c:ℝ) (a:Value) : pack (c • a)=c • pack a := rfl
  simp only [hpack_add,hpack_smul,weightedOutput,weight,Real.rpow_zero,inv_one,one_smul]

def toZero (nu:ℝ) (z:EnergyCarrier nu×OutputL2) : EnergyCarrier 0×OutputL2 :=
  (KWA3WeightNormalization.normalize nu z.1,z.2-weightPerturbation nu (KWA3WeightNormalization.normalize nu z.1))

def fromZero (nu:ℝ) (z:EnergyCarrier 0×OutputL2) : EnergyCarrier nu×OutputL2 :=
  ((KWA3WeightNormalization.normalize nu).symm z.1,z.2+weightPerturbation nu z.1)

theorem to_zero_continuous (nu:ℝ) : Continuous (toZero nu) :=
  ((KWA3WeightNormalization.normalize nu).continuous.comp continuous_fst).prodMk
    (continuous_snd.sub ((weightPerturbation nu).continuous.comp
      ((KWA3WeightNormalization.normalize nu).continuous.comp continuous_fst)))

theorem from_zero_continuous (nu:ℝ) : Continuous (fromZero nu) :=
  ((KWA3WeightNormalization.normalize nu).symm.continuous.comp continuous_fst).prodMk
    (continuous_snd.add ((weightPerturbation nu).continuous.comp continuous_fst))

theorem to_from_zero (nu:ℝ) (z:EnergyCarrier 0×OutputL2) :
    toZero nu (fromZero nu z)=z := by
  simp [toZero,fromZero]

theorem from_to_zero (nu:ℝ) (z:EnergyCarrier nu×OutputL2) :
    fromZero nu (toZero nu z)=z := by
  simp [toZero,fromZero]

theorem to_zero_core (d:Data) (hs:ScalarSmooth d) (nu:ℝ) (u:Correction) (hu:Core u) :
    toZero nu (coreElement nu u hu,staticCoreOutput d hs nu u hu)=
      (coreElement 0 (weightedCorrection nu u) (core_weighted nu u hu),
        staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu)) := by
  unfold toZero
  rw [static_core_conjugation d hs nu u hu]
  simp only [add_sub_cancel_right,normalize_core]

theorem from_zero_core (d:Data) (hs:ScalarSmooth d) (nu:ℝ) (u:Correction) (hu:Core u) :
    fromZero nu (coreElement 0 u hu,staticCoreOutput d hs 0 u hu)=
      (coreElement nu (weightedCorrection (-nu) u) (core_weighted (-nu) u hu),
        staticCoreOutput d hs nu (weightedCorrection (-nu) u) (core_weighted (-nu) u hu)) := by
  have hh:=congrArg (fromZero nu)
    (to_zero_core d hs nu (weightedCorrection (-nu) u) (core_weighted (-nu) u hu))
  simp only [from_to_zero,core_weight_inverse nu u hu] at hh
  exact hh.symm

theorem graph_to_zero (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (X:EnergyCarrier nu) (f:OutputL2) (h:(X,f)∈closedGraph d hs nu) :
    toZero nu (X,f)∈closedGraph d hs 0 := by
  obtain ⟨u,hu,hlim⟩:=graph_sequence d hs nu X f h
  apply (closed_graph d hs 0).mem_of_tendsto
    ((to_zero_continuous nu).continuousAt.tendsto.comp hlim)
  filter_upwards [] with n
  simp only [Function.comp_apply]
  rw [to_zero_core]
  exact core_pair_mem d hs 0 _ _

theorem graph_from_zero (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (X:EnergyCarrier 0) (f:OutputL2) (h:(X,f)∈closedGraph d hs 0) :
    fromZero nu (X,f)∈closedGraph d hs nu := by
  obtain ⟨u,hu,hlim⟩:=graph_sequence d hs 0 X f h
  apply (closed_graph d hs nu).mem_of_tendsto
    ((from_zero_continuous nu).continuousAt.tendsto.comp hlim)
  filter_upwards [] with n
  simp only [Function.comp_apply]
  rw [from_zero_core]
  exact core_pair_mem d hs nu _ _

/-- Both graph inclusions are proved from genuine compact-core sequences. -/
theorem graph_iff (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (X:EnergyCarrier nu) (f:OutputL2) :
    (X,f)∈closedGraph d hs nu ↔
      (KWA3WeightNormalization.normalize nu X,f-weightPerturbation nu (KWA3WeightNormalization.normalize nu X))∈closedGraph d hs 0 := by
  constructor
  · exact graph_to_zero d hs nu X f
  · intro h
    have hh:=graph_from_zero d hs nu _ _ h
    change fromZero nu (toZero nu (X,f))∈closedGraph d hs nu at hh
    simpa only [from_to_zero] using hh

end KWA3WeightGraph
