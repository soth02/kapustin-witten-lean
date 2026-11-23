import LocalizedWeakSourceLp
import P8ActualLocalL16
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace KWLocalizedWeakSource
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWWeakClifford KWWeakScalar
open MeasureTheory Set Filter Module Function
open scoped ENNReal Topology ContDiff

/-- A genuine smooth plateau is retained, rather than only a value at p. -/
theorem smooth_plateau_inside (p : Point) (N : Set Point) (hN : N∈𝓝 p) :
    ∃chi : Point→ℝ,∃W : Set Point,
      ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi⊆N ∧
      IsOpen W ∧ p∈W ∧ W⊆N ∧ (∀q∈W,chi q=1) ∧ (∀q,0≤chi q∧chi q≤1) := by
  obtain ⟨r,hr,hrN⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp hN
  let c : ContDiffBump (toEuclidean p) :=
    {rIn:=r/2,rOut:=r,rIn_pos:=half_pos hr,rIn_lt_rOut:=half_lt_self hr}
  let chi : Point→ℝ := c ∘ toEuclidean
  let W := Euclidean.ball p (r/2)
  have hs : Function.support chi⊆Euclidean.ball p r := by
    intro q hq
    have hc : toEuclidean q∈Function.support c := hq
    rwa [c.support_eq] at hc
  have hts : tsupport chi⊆Euclidean.closedBall p r := by
    rw [tsupport,←Euclidean.closure_ball _ hr.ne']
    exact closure_mono hs
  have hplateau (q : Point) (hq : q∈W) : chi q=1 :=
    c.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)
  refine ⟨chi,W,c.contDiff.comp toEuclidean.contDiff,
    Euclidean.isCompact_closedBall.of_isClosed_subset (isClosed_tsupport chi) hts,
    hts.trans hrN,Euclidean.isOpen_ball,Euclidean.mem_ball_self (half_pos hr),?_,
    hplateau,fun q=>⟨c.nonneg,c.le_one⟩⟩
  intro q hq
  apply hrN
  apply hts
  apply subset_tsupport chi
  change chi q≠0
  rw [hplateau q hq]
  norm_num

/-- A compact L8 source and an open plateau around each interior point,
constructed from the same actual field's already-certified local L16 gain. -/
theorem actual_localized_source_data (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (p : Point) (hp : p∈halfSpace) :
    ∃chi : Point→ℝ,∃W : Set Point,scalarTest chi ∧ IsOpen W ∧ p∈W ∧ W⊆halfSpace ∧
      (∀q∈W,chi q=1) ∧ (∀q,0≤chi q∧chi q≤1) ∧
      MemLp (fieldVector (physicalField d s nu X)) 16 (volume.restrict (tsupport chi)) ∧
      MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume := by
  obtain ⟨N,hNo,hNp,hNH,hu⟩ := KWP8ActualGain.actual_local_L16 d s hg nu hnu X he p hp
  obtain ⟨chi,W,hcs,hcc,hcN,hWo,hWp,hWN,hplateau,hrange⟩ :=
    smooth_plateau_inside p N (hNo.mem_nhds hNp)
  have hchi : scalarTest chi := ⟨hcs,hcc,hcN.trans hNH⟩
  have huK := hu.mono_measure (Measure.restrict_mono hcN le_rfl)
  exact ⟨chi,W,hchi,hWo,hWp,hWN.trans hNH,hplateau,hrange,huK,
    actual_localized_source_memLp d s nu hnu X he chi hchi huK⟩

theorem cutoff_component_plateau (chi : Point→ℝ) (v : Correction)
    (W : Set Point) (hc : ∀p∈W,chi p=1) (a : Slot) :
    EqOn (cutoffValue chi v a) (fun p=>coefficient v p a) W := by
  intro p hp
  simp [cutoffValue,hc p hp]

end KWLocalizedWeakSource
