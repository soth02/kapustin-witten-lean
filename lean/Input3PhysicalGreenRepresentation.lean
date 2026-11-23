import Input3LowerBranchIntegrable
import Input3PhysicalModeIntegrability
import Input3EnergyValueIntegrability
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWOneSided419 KWGraph545
open Input3AllPeriodSeparation (profile Label Space)
open Input3OriginalProjectors (band)
open Input3AllPeriod (branch)
open Input3PhysicalKernel (pt)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open GmOffDiagSym159 (cR)
open scoped Topology Interval
set_option autoImplicit false
noncomputable section
namespace Input3ForcedFlux

def forcingModes (k : ℕ) (n : Label) (F : Point→St) (s : ℝ) : V :=
  (cR (KWXprimeU0.M 3).transpose).mulVec (profile k F s n)

theorem source_L1_of_energy {k : ℕ} {lam C : ℝ} {u : MState k} (hl : -1<lam) (hu : u∈XlamS1 k lam)
    {F : Point→St} (hc : ContinuousOn F Slab) (hb : ∀ p∈Q0box k, ‖F p‖≤C*‖lift k u p‖) :
    IntegrableOn F (Q0box k) := by
  have hm := (KWMW268Seam.Q0box_open k).measurableSet
  exact ((energy_L1 hl hu).norm.const_mul C).mono'
    ((hc.mono (fun _ hp => hp.2)).aestronglyMeasurable hm) ((ae_restrict_mem hm).mono hb)

/-- Componentwise Green identity for an actual continuous integrable physical source,
with only a sequence of admissible slices at the floor and an interior upper endpoint. -/
theorem physical_green {k : ℕ} {U F : Point→St} (h : DifferentiableOn ℝ U Slab)
    (hp : PeriodicInterior k U) (hc : ContinuousOn F Slab) (hF : IntegrableOn F (Q0box k))
    (he : EqOn (lphysSlab U) F (Q0box k)) (n : Label)
    {s : ℕ → ℝ} (hs : ∀ j, 0<s j) (hz : Tendsto s atTop (𝓝[>] 0))
    (hf : Tendsto (fun j => ((s j:ℝ):ℂ) • profile k U (s j) n) atTop (𝓝 0))
    {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4) (i : Fin 24) :
    profile k U y n i =
      (∫ t in (0:ℝ)..y, (branch true k n y t).mulVec (forcingModes k n F t) i) +
      (∫ t in y..b, (branch false k n y t).mulVec (forcingModes k n F t) i) -
      (branch false k n y b).mulVec (profile k U b n) i := by
  obtain ⟨H,I⟩ := matrix_modes (cR (KWXprimeU0.M 3).transpose) hc hF n
  exact green H (fun _ ht => physical_ode k n h hp hc he ht) hs hz hf hy hyb hb i
    (lower_integrable H I ⟨hy,hyb.trans_lt hb⟩ i)

/-- On the original energy domain the lower boundary contribution disappears for all
modes simultaneously. A slice where the physical field vanishes removes the upper term. -/
theorem energy_green {k : ℕ} {lam : ℝ} {u : MState k} (hl : -1≤lam) (hu : u∈XlamS1 k lam)
    {F : Point→St} (hc : ContinuousOn F Slab) (hF : IntegrableOn F (Q0box k))
    (he : EqOn (lphysSlab (lift k u)) F (Q0box k)) {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4)
    (hzero : ∀ x : Space, lift k u (pt x b)=0) (n : Label) (i : Fin 24) :
    profile k (lift k u) y n i =
      (∫ t in (0:ℝ)..y, (branch true k n y t).mulVec (forcingModes k n F t) i) +
      (∫ t in y..b, (branch false k n y t).mulVec (forcingModes k n F t) i) := by
  obtain ⟨s,hs,hz,hf⟩ := Input3CutEnergy.good_radii hl hu
  have H := physical_green hu.1 (Input3Period.lift_per k u) hc hF he n (fun j => (hs j).1) hz (hf n) hy hyb hb i
  have z : profile k (lift k u) b n=0 := by
    funext l
    simp only [profile,Input3AllPeriodSeparation.chartCoefficient,Input3AllPeriodSeparation.coefficient,
      hzero,map_zero,mul_zero,integral_zero,Pi.zero_apply]
  simpa only [z,Matrix.mulVec_zero,Pi.zero_apply,sub_zero] using H

end Input3ForcedFlux
