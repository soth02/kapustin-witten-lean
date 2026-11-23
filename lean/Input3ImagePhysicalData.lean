import Input3ZeroImageRows
import MWLitSpModeOdeIffLphysSlabLean805

open Set Filter KWTargetPerturbation KWXprimeU1 Input3ModeJump GmOffDiagSym159
open MWLitLprimePhysicalLinearMap772 MWLitCpackElaboration1201 MWLitSpModeContract784
open MWLitSpModeOdeIffLphysSlabLean805
open scoped Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ImageData

def cf : KWFmu370.St →L[ℝ] Input3ZeroProfile.V := ContinuousLinearMap.pi fun k =>
  Complex.ofRealCLM.comp ((LinearMap.proj k : (Fin 24 → ℝ) →ₗ[ℝ] ℝ).comp
    KWXprimeU0.flat.toLinearMap).toContinuousLinearMap

theorem cf_apply (v : KWFmu370.St) : cf v = complexFlat v := rfl

def weighted (F : Point → KWFmu370.St) (p : Point) := Cpack1201 (p 3 • F p)

private theorem cast_mulVec (B : Matrix (Fin 24) (Fin 24) ℝ) (v : Fin 24 → ℝ) :
    (fun k => ((B *ᵥ v) k : ℂ)) = Complex.ofRealHom.mapMatrix B *ᵥ (fun k => (v k : ℂ)) := by
  exact funext (Complex.ofRealHom.map_mulVec B v)

private theorem packed_lower (v : KWFmu370.St) :
    cf (Cpack1201 (B1op v)) = -(Ac *ᵥ cf v) := by
  funext k
  change ((KWXprimeU0.flat (Cpack1201 (B1op v)) k : ℝ) : ℂ) = _
  rw [Cpack1201_apply,LinearEquiv.apply_symm_apply,flat_B1op,Matrix.mulVec_mulVec]
  change (((cast24 (KWXprimeU0.M 3).transpose * cast24 KWXprimeU0.B1) *ᵥ KWXprimeU0.flat v) k : ℂ) = _
  have e : cast24 (KWXprimeU0.M 3).transpose * cast24 KWXprimeU0.B1 = -cast24 KWXprimeU0.Acoord := by
    rw [← cast24_mul,← cast24_neg]
    simp [KWXprimeU0.Acoord]
  rw [e,Matrix.neg_mulVec,Pi.neg_apply,Complex.ofReal_neg]
  exact congrArg Neg.neg (congrFun (cast_mulVec (cast24 KWXprimeU0.Acoord) (KWXprimeU0.flat v)) k)

private theorem packed_normal (v : KWFmu370.St) : Cpack1201 (Mop 3 v) = v := by
  apply KWXprimeU0.flat.injective
  rw [Cpack1201_apply,LinearEquiv.apply_symm_apply,flat_Mop,Matrix.mulVec_mulVec]
  change (cast24 (KWXprimeU0.M 3).transpose * cast24 (KWXprimeU0.M 3)) *ᵥ _ = _
  rw [cast24_transpose,castT_mul_M3,Matrix.one_mulVec]

private theorem packed_horizontal (j : Fin 3) (v : KWFmu370.St) :
    cf (Cpack1201 (Mop j.castSucc v)) = Jc j *ᵥ cf v := by
  funext k
  change ((KWXprimeU0.flat (Cpack1201 (Mop j.castSucc v)) k : ℝ) : ℂ) = _
  rw [Cpack1201_apply,LinearEquiv.apply_symm_apply,flat_Mop,Matrix.mulVec_mulVec]
  change (((cast24 (KWXprimeU0.M 3).transpose * cast24 (KWXprimeU0.M j.castSucc)) *ᵥ KWXprimeU0.flat v) k : ℂ) = _
  rw [← cast24_mul]
  exact congrFun (cast_mulVec (cast24 (Jcoord j)) (KWXprimeU0.flat v)) k

/-- The actual output representative of the old physical operator, in its own
actual source packing, equals the signed expression in the four Nx slots. -/
theorem image (u : Xprime) {F : Point → KWFmu370.St}
    (he : EqOn F (KWFmu387.TVq 0 KWFmu370.St (1/3) 0
      (MWLitLprimeCLM775.LprimeLin u).val.val) (KWMW268.Q0box 0))
    {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    let U := KWHmu396.Tq 0 0 u.val
    cf (weighted F p) = cf (RhoD U 3 p) - Ac *ᵥ cf (U p) +
      ∑ j : Fin 3, Jc j *ᵥ cf (RhoD U j.castSucc p) := by
  dsimp only
  have hF : F p = lphysField u p := (he hp).trans (lphys_chart u p hp)
  rw [weighted,hF,smul_lphysField_eq_weighted u hp,lphysWeighted,Jop_apply,
    Fin.sum_univ_castSucc]
  simp only [map_add,map_sum,show Fin.last 3 = (3:Fin 4) from rfl,packed_normal,packed_lower,packed_horizontal]
  abel

end Input3ImageData
