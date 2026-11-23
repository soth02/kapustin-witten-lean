import Input3CutEnergySlices
import Input3StandardPhysicalSymbol
import HordSmoothLiftClosure852
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWL0321 KWOneSided419
open Input3PhysicalKernel (pt)
open Input3OriginalProjectors (band)
open Input3AllPeriodSeparation (Label profile)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

theorem true_operator {k : ℕ} {lam : ℝ} {u : MState k}
    (hu : u∈KsetS1 k (PhysLm0 k) lam) :
    EqOn (lphysSlab (lift k u)) 0 (Q0box k) := by
  classical
  have hd : u∈DomT k := hu.1.2.1
  have he : EqOn (lift k u) (T268 k u) (Q0box k) := fun _ hp => KWC388.lift_eq_T268 k u hp
  intro p hp
  rw [Input3AllPeriodSeparation.cartesian_congr he hp]
  apply Input3Period.unpack.injective
  change Input3Period.unpack (lphysSlab (T268 k u) p)=Input3Period.unpack 0
  rw [map_zero,←Input3RawSymbol.physical_eq _ ((hd _ hp).differentiableAt ((KWMW268Seam.Q0box_open k).mem_nhds hp))]
  have h := congrFun hu.2 (proj k p (Q0box_y hp))
  change PhysLm pstdLin k u (proj k p (Q0box_y hp))=0 at h
  rw [PhysLm_eq pstdLin k hd] at h
  change (if chart k _∈Q0box k then Pstd (corrOf (T268 k u)) (chart k _) else 0)=0 at h
  simpa only [KWMW268N.chart_proj k hp,if_pos hp] using h

/-- Only the independent interior elliptic regularity import is used to identify
the classical Fourier ODE. Energy and the equation remain on the original torus. -/
theorem true_ode (hIR : ImpCutRegStatements773.InteriorRegularity4) {k : ℕ} {lam : ℝ}
    (hl : lam<1) {u : MState k} (hu : u∈KsetS1 k (PhysLm0 k) lam)
    (n : Label) {s : ℝ} (hs : s∈band) :
    HasDerivAt (fun t => profile k (lift k u) t n)
      ((Input3AllPeriod.generator k n s).mulVec (profile k (lift k u) s n)) s :=
  Input3AllPeriodSeparation.homogeneous_ode k _ ((HordSmoothLiftClosure852.u4Telescope hIR k lam hl u hu).of_le (by simp))
    (Input3Period.lift_per k u) (true_operator hu) hs n

end Input3CutEnergy
