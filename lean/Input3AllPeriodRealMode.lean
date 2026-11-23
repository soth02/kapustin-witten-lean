import Input3AllPeriodAction
import Input3AllPeriodTorus
open KWTargetPerturbation KWMW268 KWFmu370 CubeOrthogonality1160 GmOffDiagSym159 Input3SeparatedKernel
open MWLitLprimePhysicalLinearMap772 MWLitSpModeContract784 MWLitSpModeOdeIffLphysSlabLean805
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

def realize : Vec →L[ℝ] St :=
  KWXprimeU0.flat.symm.toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin 24 => Complex.reCLM.comp (ContinuousLinearMap.proj j)))

def realMode (k : ℕ) (n : Lattice) (w : ℝ→Vec) (p : Point) : St :=
  realize (phase (a k) n (horizontal p) • w (p 3))

theorem realMode_formula (k : ℕ) (n : Lattice) (w : ℝ→Vec) (p : Point) :
    realMode k n w p = KWXprimeU0.flat.symm (fun l => (phase (a k) n (fun j => p j.castSucc)*w (p 3) l).re) := rfl

theorem realize_map (B : Matrix (Fin 24) (Fin 24) ℚ) (v : Vec) :
    KWXprimeU0.flat (realize ((cR B).mulVec v)) = (cast24 B).mulVec (KWXprimeU0.flat (realize v)) := by
  have h := flat_read_mul B 0 (fun i _ => v i)
  exact h

theorem realize_J (j : Fin 3) (v : Vec) : Mop 3 (realize ((Jc j).mulVec v))=Mop j.castSucc (realize v) :=
  decode_J j 0 (fun i _ => v i)

theorem realize_A (v : Vec) : Mop 3 (realize (Ac.mulVec v)) = -B1op (realize v) :=
  decode_A 0 (fun i _ => v i)

theorem realize_real_smul (t : ℝ) (v : Vec) : realize ((t:ℂ) • v)=t • realize v := by
  change realize (t • v) = _
  exact map_smul realize t v

theorem real_projected (v : Vec) : KWXprimeU0.PiPlus (realize v)=realize ((cR KWXprimeU0.PiCoord).mulVec v) := by
  apply KWXprimeU0.flat.injective
  rw [realize_map]
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  exact KWXprimeU0.flat.apply_symm_apply _

end Input3AllPeriod
