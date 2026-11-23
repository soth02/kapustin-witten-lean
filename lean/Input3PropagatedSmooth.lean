import Input3InteriorFourierSeries
import Input3InteriorReconstruction
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 Input3AllPeriod
open Input3AllPeriodSeparation (profile)
open Input3OriginalProjectors (band)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

/-- Smoothness on every band obtained using physical data on just one strictly
higher interior slice. The bounds only use the fixed original horizontal period. -/
theorem band_smooth {k : ℕ} {U : Point→St} (hc : ContinuousOn U Slab) (hp : PeriodicInterior k U)
    (prop : Propagates k U) {a d b : ℝ} (ha : 0<a) (had : a<d) (hdb : d<b) (hb : b<4) :
    ContDiffOn ℝ ∞ U (window a d) := by
  let w := fun n y => profile k U y n
  obtain ⟨H,hH,hh⟩ := majorant hc prop ha had hdb hb
  have hd (n) (y : ℝ) (hy : y∈Ioo a d) : HasDerivAt (w n) ((generator k n y).mulVec (w n y)) y :=
    branch_profile_ode k n _ (fun hy hb hlt => prop n hy hb hlt) ⟨ha.trans hy.1,hy.2.trans (hdb.trans hb)⟩
  have hx := series_smooth ha w hd hH hh (polynomial_id k)
  apply (realize.contDiff.comp_contDiffOn hx).congr
  intro p hy
  exact (reconstruct hc hp ⟨ha.trans hy.1,hy.2.trans (hdb.trans hb)⟩
    (show Summable H by simpa only [pow_zero,one_mul] using hH.2 0) (fun n => hh n _ hy)).symm

/-- A continuous horizontally periodic field with propagated true Fourier
coefficients is smooth on the full open slab. -/
theorem propagated_smooth {k : ℕ} {U : Point→St} (hc : ContinuousOn U Slab) (hp : PeriodicInterior k U)
    (prop : Propagates k U) : ContDiffOn ℝ ∞ U Slab := by
  intro p h
  obtain ⟨a,ha,hay⟩ := exists_between h.1
  obtain ⟨d,hyd,hd4⟩ := exists_between h.2
  obtain ⟨b,hdb,hb⟩ := exists_between hd4
  exact ((band_smooth hc hp prop ha (hay.trans hyd) hdb hb).contDiffAt
    ((window_open a d).mem_nhds (show p∈window a d from ⟨hay,hyd⟩))).contDiffWithinAt

end Input3InteriorSmooth
