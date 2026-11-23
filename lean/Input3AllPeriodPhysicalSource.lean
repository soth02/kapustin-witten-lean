import Input3AllPeriodRealSlots
import Input3AllPeriodForcedSolution
open Set Filter KWTargetPerturbation KWMW268 KWFmu370 CubeOrthogonality1160 GmOffDiagSym159 Input3SeparatedKernel
open MWLitLprimePhysicalLinearMap772
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem modal_balance (k : ℕ) (n : Lattice) (y : ℝ) (z : ℂ) (w g : Vec) :
    z • (((y⁻¹:ℝ):ℂ) • g + (generator k n y).mulVec w) +
      (∑ j : Fin 3, (Jc j).mulVec ((Complex.I*(frequency k n j:ℂ)) • (z • w))) =
      ((y⁻¹:ℝ):ℂ) • (z • g) + ((y⁻¹:ℝ):ℂ) • Ac.mulVec (z • w) := by
  have hb (W : Vec) : (generator k n y).mulVec W +
      (∑ j : Fin 3, (Jc j).mulVec ((Complex.I*(frequency k n j:ℂ)) • W)) =
      ((y⁻¹:ℝ):ℂ) • Ac.mulVec W := by
    simp only [generator,symbol,Fin.sum_univ_three,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.mulVec_smul,
      smul_add,smul_smul,neg_mul,neg_smul,Matrix.neg_mulVec]
    abel
  rw [smul_add,smul_comm z (((y⁻¹:ℝ):ℂ)) g,←Matrix.mulVec_smul (generator k n y) z w,add_assoc,hb]

theorem physical_forced (k : ℕ) (n : Lattice) (w g : ℝ→Vec) (p : Point)
    (hw : HasDerivAt w (((((p 3)⁻¹:ℝ):ℂ)) • g (p 3) + (generator k n (p 3)).mulVec (w (p 3))) (p 3)) :
    lphysSlab (realMode k n w) p = (p 3)⁻¹ • Jop (Mop 3 (realMode k n g p)) := by
  let z := phase (a k) n (horizontal p)
  let dy := z • (((((p 3)⁻¹:ℝ):ℂ)) • g (p 3) + (generator k n (p 3)).mulVec (w (p 3)))
  let dx := fun j : Fin 3 => (Complex.I*(frequency k n j:ℂ)) • (z • w (p 3))
  have e := congrArg (fun v : Vec => Mop 3 (realize v)) (modal_balance k n (p 3) z (w (p 3)) (g (p 3)))
  change Mop 3 (realize (dy + ∑ j, (Jc j).mulVec (dx j))) = _ at e
  simp only [map_add,map_sum,realize_J,realize_real_smul,map_smul,realize_A,smul_neg] at e
  unfold lphysSlab
  rw [Fin.sum_univ_castSucc]
  simp only [show Fin.last 3=(3:Fin 4) from rfl,realMode_horizontal k n w hw.differentiableAt,realMode_vertical k n w hw]
  change Jop ((∑ j : Fin 3,Mop j.castSucc (realize (dx j))) + Mop 3 (realize dy) + (p 3)⁻¹ • B1op (realize (z • w (p 3)))) =
    (p 3)⁻¹ • Jop (Mop 3 (realize (z • g (p 3))))
  rw [Jop_apply,Jop_apply,add_comm _ (Mop 3 _),e]
  abel

theorem action_physical (k : ℕ) (n : Lattice) (hn : n≠0) (g : ℝ→Vec) (hc : ContinuousOn g (Ioo 0 4))
    {B : ℝ} (hB : 0≤B) (hb : ∀ s ∈ Ioo (0:ℝ) 4, ‖g s‖≤B) {p : Point} (hp : p∈KWMW272.Slab) :
    lphysSlab (realMode k n (action k n g)) p = (p 3)⁻¹ • Jop (Mop 3 (realMode k n g p)) :=
  physical_forced k n _ _ p ((solve_nonzero k n hn g hc hB hb).2.1 (p 3) hp)

end Input3AllPeriod
