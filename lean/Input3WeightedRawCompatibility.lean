import Input3WeightedSectionCompatibility
import Input3AllPeriodStateDescent
import OneSided419

open Set KWTargetPerturbation KWMW268 KWOneSided419 KWFmu370
open Input3OneSidedAction (weight)
open KWXprimeU1 (TraceBC)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open Input3AllPeriodRealization (raw chart_height)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedUniqueness

/-- On the uncut original one-sided carrier the normalized field bound is one
of the defining inequalities, at each geometry index and exponent. -/
theorem growth_of_original {k : ℕ} {μ : ℝ} {v : MState k} (hv : v∈HmuS1 k μ)
    {U : Point→St} (he : EqOn U (T268 k v) (Q0box k)) : Growth k μ U := by
  obtain ⟨_,_,C,_,hV,_⟩ := hv
  refine ⟨C,fun p hp => ?_⟩
  have h := hV.1 p hp
  change ‖rS1 (p 3)^(-μ) • T268 k v p‖ ≤ C at h
  simpa only [weight,Real.rpow_neg (rS1_pos hp.2.1).le,he hp] using h

theorem raw_eq {k : ℕ} {U V : Point→St} (e : EqOn U V KWMW272.Slab) :
    raw k U=raw k V := by
  funext m
  simp only [raw]
  split_ifs with h
  · exact e (show chart k m∈KWMW272.Slab from h)
  · rfl

/-- Representatives of the actual one-sided raw spaces yield one canonical ambient
state, including every seam and both prescribed face values. -/
theorem original_raw_compatibility (k : ℕ) {μ ν : ℝ} (hm : -1<μ) (hn : -1<ν) {v w : MState k}
    (hv : v∈HmuS1 k μ) (hw : w∈HmuS1 k ν) (U V : Point→St)
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (hV : ContDiffOn ℝ 1 V KWMW272.Slab)
    (pU : KWGraph545.PeriodicInterior k U) (pV : KWGraph545.PeriodicInterior k V)
    (eU : EqOn U (T268 k v) (Q0box k)) (eV : EqOn V (T268 k w) (Q0box k))
    (tU : TraceBC U) (tV : TraceBC V) (hF : EqOn (lphysSlab U) (lphysSlab V) (Q0box k)) :
    raw k U=raw k V :=
  raw_eq (physical_unique k hm hn U V hU hV pU pV (growth_of_original hv eU)
    (growth_of_original hw eV) tU tV hF)

end Input3WeightedUniqueness
