import Input3CosineFiniteData
import Input3CubeIntegration

open Set MeasureTheory KWTargetPerturbation
open Input3OriginalProjectors (cell Q Label band)
open Input3PhysicalKernel (pt pt_height)
open Input3FiniteChart (Space)
open KWFmu370 (St)
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

theorem cube_translate_st (g : Space → St) (hc : Continuous g) (hp : Input3PeriodicHolder.Periodic g) (x : Space) :
    (∫ r in cell, g (r+x))=∫ r in cell,g r := by
  apply KWXprimeU0.flat.injective
  funext j
  let L : St →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp KWXprimeU0.flat.toLinearMap.toContinuousLinearMap
  change L (∫ r in cell,g (r+x))=L (∫ r in cell,g r)
  have hi : IntegrableOn (fun r => g (r+x)) cell := CubeOrthogonality1160.integrableOn_Q_of_continuous 3
    (hc.comp (continuous_id.add continuous_const))
  have hi' : IntegrableOn g cell := CubeOrthogonality1160.integrableOn_Q_of_continuous 3 hc
  rw [←L.integral_comp_comm hi,←L.integral_comp_comm hi']
  have h := Input3CubeTorus.cube_translate (fun r => (L (g r) : ℂ))
    (Complex.continuous_ofReal.comp (L.continuous.comp hc)) (fun r i => congrArg (fun w : St => (L w : ℂ)) (hp r i)) x
  rw [integral_complex_ofReal,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem recenter (k : Space → ℝ) (hk : Continuous k) (hper : ∀ r j, k (r+Pi.single j 6)=k r)
    (hev : ∀ r, k (-r)=k r) (U : Point → St) (hc : ContinuousOn U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) (p : Point) (hps : p∈KWMW272.Slab) :
    mean k U p = ∫ r in cell, k r • U (pt (r+Input3PeriodicHolder.horiz p) (p 3)) := by
  let x := Input3PeriodicHolder.horiz p
  let g := fun r : Space => k (r-x) • U (pt r (p 3))
  have hgc : Continuous g := (hk.comp (continuous_id.sub continuous_const)).smul
    (Input3OriginalProjectors.slice_cont U hc hps)
  have hgp : Input3PeriodicHolder.Periodic g := by
    intro z j
    dsimp only [g]
    rw [show z+Pi.single j 6-x=(z-x)+Pi.single j 6 by abel,hper]
    exact congrArg (fun w => k (z-x) • w) (Input3PeriodicHolder.slice_periodic hp hps z j)
  have he (r : Space) : k (x-r)=k (r-x) := by rw [←neg_sub r x,hev]
  calc
    mean k U p = ∫ r in cell, g r := by simp only [mean,g,←show x=Input3PeriodicHolder.horiz p from rfl,he]
    _ = ∫ r in cell, g (r+x) := (cube_translate_st g hgc hgp x).symm
    _ = _ := by simp only [g,x,add_sub_cancel_right]

theorem translate_dist (p q : Point) (r : Space) :
    dist (pt (r+Input3PeriodicHolder.horiz p) (p 3)) (pt (r+Input3PeriodicHolder.horiz q) (q 3))=dist p q := by
  have e (v : Point) : pt (r+Input3PeriodicHolder.horiz v) (v 3) = pt r 0 + v := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · change v 3=0+v 3; simp
    · simp [pt,Input3PeriodicHolder.horiz,Fin.snoc_castSucc]
  rw [e,e,dist_add_left]

end Input3PositiveApprox
