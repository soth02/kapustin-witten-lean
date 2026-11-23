import Input3GuardedFiveRowResidual
import MWLitSpModeOdeIffLphysSlabLean805Mat

open GmOffDiagSym159 KWTargetPerturbation Input3PhysicalKernel
open MWLitLprimePhysicalLinearMap772
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
namespace Input3FiveRowResidual

abbrev R24 := Matrix (Fin 24) (Fin 24) ℝ

private theorem realMatrix_zero (A : R24) (h : Complex.ofRealHom.mapMatrix A = (0 : M24)) :
    A = 0 := by
  ext k l
  exact Complex.ofReal_injective (congrArg (fun B : M24 => B k l) h)

private theorem real_residual (p q : Point) (hg : Guard p q) :
    let B := fun i => realRow i (disp p q) (p 3) (q 3)
    B 4 - MWLitSpModeContract784.cast24 KWXprimeU0.Acoord * B 0 +
      (MWLitSpModeContract784.cast24 (MWLitSpModeContract784.Jcoord 0) * B 1 +
       MWLitSpModeContract784.cast24 (MWLitSpModeContract784.Jcoord 1) * B 2 +
       MWLitSpModeContract784.cast24 (MWLitSpModeContract784.Jcoord 2) * B 3) = 0 := by
  intro B
  apply realMatrix_zero
  rw [map_add, map_sub, map_mul, map_add, map_add, map_mul, map_mul, map_mul]
  have hC (i : Fin 5) : Complex.ofRealHom.mapMatrix (B i) = complexRow i (p 3,q 3) (disp p q) :=
    (GmLiteralReal271.literal_real271 i (p 3,q 3) (disp p q)).2.2
  simp only [hC]
  exact guarded_rows p q hg

private theorem flat_Mop (j : Fin 4) (v : KWFmu370.St) :
    KWXprimeU0.flat (Mop j v) = MWLitSpModeContract784.cast24 (KWXprimeU0.M j) *ᵥ KWXprimeU0.flat v := by
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem flat_B1op (v : KWFmu370.St) :
    KWXprimeU0.flat (B1op v) = MWLitSpModeContract784.cast24 KWXprimeU0.B1 *ᵥ KWXprimeU0.flat v := by
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The literal 772/775 packing, principal maps and lower-order map annihilate
the five off-diagonal kernel rows on every original fibre input. -/
theorem physical_residual (p q : Point) (hg : Guard p q) (v : KWFmu370.St) :
    Jop ((∑ j : Fin 4, Mop j (physical j.succ p q v)) + B1op (physical 0 p q v)) = 0 := by
  let u := KWXprimeU0.flat v
  let M := MWLitSpModeContract784.cast24 (KWXprimeU0.M 3)
  have h := congrArg (fun A : R24 => M *ᵥ (A *ᵥ u)) (real_residual p q hg)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.mulVec_zero, M,
    MWLitSpModeOdeIffLphysSlabLean805.M3_mulVec_Acoord,
    MWLitSpModeOdeIffLphysSlabLean805.M3_mulVec_Jcoord, sub_neg_eq_add] at h
  rw [Jop_apply]
  apply KWXprimeU0.flat.injective
  simp only [Fin.sum_univ_four, map_add, map_zero, flat_Mop, flat_B1op, flat_action _ p q hg]
  simp only [u, show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
    show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h
  rw [← h]
  ac_rfl

end Input3FiveRowResidual
