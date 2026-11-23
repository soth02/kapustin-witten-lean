import Input3ProjectedPhysicalEquation
import Input3FiniteDimg920
import Input3PairedPhysical

open KWTargetPerturbation Set Filter KWXprimeU1 Input3ImageData Input3FiniteDimg
open MWLitSpModeContract784 MWLitLprimePhysicalLinearMap772 Input3SourceCutoffs
open Input3PhysicalKernel (pt pt_height)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteChart

theorem original_rows_of_paired (u : Xprime) (F : Point → KWFmu370.St)
    (hFc : ContinuousOn F KWMW272.Slab) (hFp : KWGraph545.PeriodicInterior 0 F)
    (he : ImageEq F u) {n : Fin 3 → ℤ} (hn : n ≠ 0) {t : Space}
    (htQ : t ∈ CubeOrthogonality1160.Q 3) (ht : angle n t = Real.pi/2)
    (hu : EqOn (chart u) (embedModeProfile n (sampleProfile (chart u) t)) (KWMW268.Q0box 0))
    (p : Point) (hp : p ∈ KWMW268.Q0box 0) : RowImage u F p := by
  let w := sampleProfile (chart u) t
  let g := sampleProfile F t
  obtain ⟨hw,hg,hphys⟩ := sampled_physics u he hn htQ ht hu
  obtain ⟨U,_,_,heu,_,htrace⟩ := u.property
  obtain ⟨C,_,hB,_⟩ := KWXprimeCore292.rho_val u
  have hb : ∃ B : ℝ, ∀ q ∈ KWMW268.Q0box 0, ‖U q‖ ≤ B :=
    ⟨C,fun q hq => (heu hq).symm ▸ hB.1 q hq⟩
  obtain ⟨hc,hper,D,hD,hR⟩ := weighted_admissible hFc hFp he
  have hs : EqOn (weighted F) (Input3PairedImage.source n g) (KWMW268.Q0box 0) := by
    intro q hq
    simp only [Input3PairedImage.source,weighted,Jop_apply,hg hq,g]
  let x : Space := fun j => p j.castSucc
  have ep : pt x (p 3) = p := by
    funext j
    refine Fin.lastCases (pt_height ..) (fun j => ?_) j
    exact Fin.snoc_castSucc ..
  have hrow (i : Fin 5) := Input3PairedImage.physical n hn w g U (weighted F)
    (heu.trans hu) hs hb htrace hw hphys hc hper hD hR x (p 3) (ep.symm ▸ hp) i
  have hloc : U =ᶠ[𝓝 p] chart u :=
    Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open 0).mem_nhds hp) (fun _ h => heu h)
  constructor
  · simpa only [ep,Fin.cases_zero,heu hp] using hrow 0
  · intro j
    simpa only [ep,Fin.cases_succ,RhoD,hloc.fderiv_eq] using hrow j.succ

theorem nonzero_image (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime)
    (hI2 : ProjectionChart PiX) : NonzeroImage PiX := by
  intro n hn v F hFc hFp he p hp
  obtain ⟨t,htQ,ht⟩ := interior_quarter n hn
  exact original_rows_of_paired (PiX n v) F hFc hFp he hn htQ ht
    (projected_profile PiX hI2 hn htQ ht v) p hp

/-- The G2 application of Written 920 for the actual corrected kernel and mass. -/
theorem dimg_actual (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime) (hI2 : ProjectionChart PiX)
    (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → Xprime) (F : Point → KWFmu370.St)
    (hFc : ContinuousOn F KWMW272.Slab) (hFp : KWGraph545.PeriodicInterior 0 F)
    (hFe : ImageEq F (∑ n ∈ S, PiX n (w n))) (p : Point) (hp : p ∈ KWMW268.Q0box 0) :
    action 0 (weighted F) p = KWHmu396.Tq 0 0 (∑ n ∈ S, PiX n (w n)).val p ∧
    ∀ j : Fin 4, action j.succ (weighted F) p = RhoD (KWHmu396.Tq 0 0 (∑ n ∈ S, PiX n (w n)).val) j p :=
  dimg_of_nonzero PiX hI2 (nonzero_image PiX hI2) S w F hFc hFp hFe p hp

end Input3FiniteChart
