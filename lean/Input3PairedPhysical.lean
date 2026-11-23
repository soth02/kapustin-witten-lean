import Input3PairedProfile

open KWTargetPerturbation KWXprimeU1 Input3PhysicalKernel Input3SourceHeight Input3SourceModes
open GmOffDiagSym159 Input3SeparatedKernel Input3SourceInverse CubeOrthogonality1160
open MWLitSpModeContract784 (ModeState embedModeProfile)
open MWLitLprimePhysicalLinearMap772 (lphysSlab Jop)
open Input3SourceCutoffs MeasureTheory Set
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3PairedImage

/-- With the original real source/solution representatives identified on the open cell,
the subtracted 920 physical action recovers the value and the four original ρD slots. -/
theorem physical (n : Lattice) (hn : n ≠ 0) (w g : ℝ → ModeState) (U H : Point → KWFmu370.St)
    (hU : EqOn U (embedModeProfile n w) (KWMW268.Q0box 0))
    (hH : EqOn H (source n g) (KWMW268.Q0box 0))
    (hUB : ∃ M : ℝ, ∀ p ∈ KWMW268.Q0box 0, ‖U p‖ ≤ M) (hT : TraceBC U)
    (hw : ∀ s ∈ Ioo (0:ℝ) 4, DifferentiableAt ℝ w s)
    (hphys : ∀ p ∈ KWMW268.Q0box 0, lphysSlab (embedModeProfile n w) p = Jop (embedModeProfile n g p))
    (hc : ContinuousOn H KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 H)
    {C : ℝ} (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C H)
    (x : Tangent) (y : ℝ) (hp : pt x y ∈ KWMW268.Q0box 0) (i : Fin 5) :
    action i H (pt x y) = Fin.cases (U (pt x y)) (fun j => RhoD U j (pt x y)) i := by
  let p := pt x y
  have hs : y ∈ Ioo (0:ℝ) 4 := (pt_slab x y).1 (show p ∈ KWMW272.Slab from hp.2)
  have hx (s : ℝ) (_ : s ∈ Ioo (0:ℝ) 4) (z : Tangent) (hz : pt z s ∈ KWMW268.Q0box 0) (l : Fin 24) :
      coord l (H (pt z s)) = ((phase 3 n z * forcing g s l).re : ℂ) := by
    rw [hH hz,source_coord]
  have hh := profile_data n hn H (forcing g) hx
  have hwb := (profile_data n hn U (fun s => encode (w s)) (fun s _ z hz k => by
    rw [hU hz,embed_coord])).2 hUB
  have rows := nonzero_rows n hn (fun s => encode (w s)) (forcing g) (hh.1 hc)
    (hh.2 ⟨C,hR.1⟩) hwb (image_ode n hn w g hw hphys) (trace n hn w U hU hT) hs.1 hs.2
  have localEq : U =ᶠ[nhds p] embedModeProfile n w :=
    Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open 0).mem_nhds hp) (fun _ h => hU h)
  have hslots (j : Fin 4) : RhoD U j p = RhoD (embedModeProfile n w) j p := by
    rw [RhoD,RhoD,localEq.fderiv_eq]
  apply KWXprimeU0.flat.injective
  funext k
  apply Complex.ofReal_injective
  change coord k (action i H (pt x y)) = coord k (Fin.cases (U p) (fun j => RhoD U j p) i)
  rw [real_action n hn (forcing g) H hc hP hC hR i x y hp k hx]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cases_zero,rows.2.1,hU hp,embed_coord]
  · rw [Fin.cases_succ,hslots]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [show (Fin.last 3).succ = (4:Fin 5) from rfl,rows.2.2.2]
      exact (embed_normal n w x y (hw y hs) k).symm
    · rw [show j.castSucc.succ=j.succ.castSucc from rfl,rows.2.2.1,embed_tangent n w x y (hw y hs)]

end Input3PairedImage
