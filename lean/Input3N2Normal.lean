import Input3N2Size
import Input3OriginalFiveRowResidual
open MeasureTheory KWTargetPerturbation Input3PhysicalKernel Input3Shell GmOffDiagSym159
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Input3N2

abbrev M := Matrix (Fin 24) (Fin 24) ℝ
noncomputable def opA : Input3Shell.Op := GmLiftAssy269.liftL269 (MWLitSpModeContract784.cast24 KWXprimeU0.Acoord)
noncomputable def opJ (j : Fin 3) : Input3Shell.Op := GmLiftAssy269.liftL269 (MWLitSpModeContract784.cast24 (MWLitSpModeContract784.Jcoord j))

private theorem lift_mul (L B : M) : GmLiftAssy269.liftL269 (L*B) = (GmLiftAssy269.liftL269 L).comp (GmLiftAssy269.liftL269 B) := by
  apply ContinuousLinearMap.ext
  intro v
  change KWXprimeU0.flat.symm ((L*B) *ᵥ (KWXprimeU0.flat v)) =
    KWXprimeU0.flat.symm (L *ᵥ (KWXprimeU0.flat (KWXprimeU0.flat.symm (B *ᵥ KWXprimeU0.flat v))))
  rw [LinearEquiv.apply_symm_apply,Matrix.mulVec_mulVec]

theorem normal_kernel (ζ : ℝ → ℝ) (p q : Point) :
    near ζ 4 p q = opA.comp (near ζ 0 p q) -
      ((opJ 0).comp (near ζ 1 p q) + (opJ 1).comp (near ζ 2 p q) + (opJ 2).comp (near ζ 3 p q)) := by
  by_cases h : Guard p q
  · let B := fun i => realRow i (disp p q) (p 3) (q 3)
    let L := MWLitSpModeContract784.cast24 KWXprimeU0.Acoord
    let J := fun j => MWLitSpModeContract784.cast24 (MWLitSpModeContract784.Jcoord j)
    have hmat : B 4 - L * B 0 + (J 0 * B 1 + J 1 * B 2 + J 2 * B 3) = 0 := by
      have HC (i : Fin 5) : Complex.ofRealHom.mapMatrix (B i) = complexRow i (p 3,q 3) (disp p q) :=
        (GmLiteralReal271.literal_real271 i (p 3,q 3) (disp p q)).2.2
      have hh : Complex.ofRealHom.mapMatrix (B 4 - L*B 0 + (J 0*B 1 + J 1*B 2 + J 2*B 3)) = 0 := by
        rw [map_add,map_sub,map_mul,map_add,map_add,map_mul,map_mul,map_mul]
        simp only [HC]
        exact Input3FiveRowResidual.guarded_rows p q h
      ext k l
      exact Complex.ofReal_injective (congrArg (fun N : Matrix (Fin 24) (Fin 24) ℂ => N k l) hh)
    have hm : B 4 = L * B 0 - (J 0 * B 1 + J 1 * B 2 + J 2 * B 3) := by
      calc
        _ = (B 4 - L*B 0 + (J 0 * B 1 + J 1 * B 2 + J 2 * B 3)) + (L * B 0 - (J 0 * B 1 + J 1 * B 2 + J 2 * B 3)) := by abel
        _ = _ := by rw [hmat,zero_add]
    have hlin := congrArg GmLiftAssy269.liftL269 hm
    simp only [map_sub,map_add,lift_mul] at hlin
    simp only [near,onGuard _ _ _ h.1 h.2.1 h.2.2,opA,opJ,ContinuousLinearMap.comp_smul]
    simpa only [B,L,J,smul_sub,smul_add] using congrArg (fun K : Input3Shell.Op => ζ (rT p q / p 3) • K) hlin
  · simp [near,offGuard _ _ _ h]

end Input3N2
