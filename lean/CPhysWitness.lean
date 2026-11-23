import CPhysControls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Control 5 — a genuine nonzero smooth core, and the capstone on it

The identity of Gate C is stated for every `SliceCore`.  This file exhibits one
that is smooth, compactly supported, strictly inside the positive-height region,
and **not** identically zero, so the capstone is not vacuous.  No indicator is
substituted for a smooth field.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWPhysWitness

open MeasureTheory Measure Set Metric Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWCSliceJets KWRegularityImports
open scoped ContDiff ENNReal

/-- A point at height two. -/
def centre : SpatialPoint := ![0, 0, 2]

/-- A smooth bump of radius one about it. -/
def phi : ContDiffBump centre where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

@[simp] theorem phi_rOut : phi.rOut = 1 := rfl

theorem phi_centre : phi centre = 1 :=
  phi.one_of_mem_closedBall (mem_closedBall_self (by norm_num [phi]))

/-- Put the bump in every slot of the first field; the second field is zero. -/
def witness : SliceCorrection := (fun z => fun _ _ => phi z, fun _ => fun _ _ => 0)

theorem witness_support :
    Function.support (sliceValue witness) ⊆ Function.support (⇑phi) := by
  intro z hz
  by_contra hns
  rw [Function.nmem_support] at hns
  exact hz (by simp [sliceValue, witness, hns]; rfl)

theorem witness_height {z : SpatialPoint} (hz : z ∈ tsupport (⇑phi)) : 0 < z 2 := by
  rw [ContDiffBump.tsupport_eq, phi_rOut] at hz
  have h := (dist_pi_le_iff zero_le_one).1 (mem_closedBall.1 hz) 2
  have h2 : |z 2 - centre 2| ≤ 1 := by simpa [Real.dist_eq] using h
  have hc : centre 2 = (2:ℝ) := rfl
  rw [hc] at h2
  cases' abs_le.1 h2 with hl hr
  linarith

/-- **Control 5 (a).**  The witness is an actual `SliceCore`. -/
theorem witness_core : SliceCore witness := by
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiff.prodMk ?_ ?_
    · exact contDiff_pi.mpr (fun _ => contDiff_pi.mpr (fun _ => phi.contDiff))
    · exact contDiff_const
  · exact phi.hasCompactSupport.mono' (witness_support.trans subset_closure)
  · exact fun z hz => witness_height
      (closure_mono witness_support hz)

/-- **Control 5 (b).**  It is not the zero field: every slot of the first component
has value one at the centre. -/
theorem witness_nonzero (s : Slot) (hs : s.1 = 0) :
    sliceCoefficient witness centre s = 1 := by
  simp [sliceCoefficient, hs, witness, phi_centre]

theorem witness_density_pos : 0 < spatialDensity witness centre := by
  have hH : ∀ s : Slot, s.1 = 0 →
      0 < (sliceCoefficient witness centre s / centre 2) ^ 2 := by
    intro s hs
    rw [witness_nonzero s hs]
    have : centre 2 = (2:ℝ) := rfl
    rw [this]
    norm_num
  rw [spatialDensity_slots]
  refine Finset.sum_pos' (fun s _ => by positivity) ?_
  refine ⟨(0, 0, 0), Finset.mem_univ _, ?_⟩
  have := hH (0, 0, 0) rfl
  have hnn : (0:ℝ) ≤ ∑ axis : Fin 3,
      (spatialCoordDeriv (fun q => sliceCoefficient witness q (0,0,0)) centre axis) ^ 2 := by
    positivity
  linarith

/-- **Control 5 (c).**  The Gate C identity, on this actual nonzero smooth core. -/
theorem witness_cone_identity :
    ∫⁻ z, ENNReal.ofReal (spatialDensity witness z) ∂spatialMeasure
      = ∫⁻ r in Ioi (0:ℝ), ∫⁻ u in Splus, ENNReal.ofReal (coneDensity witness r u)
          ∂(volume : Measure E3).toSphere :=
  lintegral_cone_energy witness_core

end KWPhysWitness
