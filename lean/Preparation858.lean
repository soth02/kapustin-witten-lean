import KerRealJoinObjects796
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open scoped ContDiff RealInnerProductSpace
namespace KerRealTypeIPreparation858

theorem inner_e (x : FieldValue) (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    @inner ℝ FieldValue _ x (e t i k) = x (t,(i,k)) := by
  simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type]

theorem proj0_apply (x : FieldValue) (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    projValue 0 x (t,(i,k)) =
      if (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i = 3) then x (t,(i,k)) else 0 := by
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [projValue, sectorBasis, a, b, inner_e, e] <;>
      norm_num [Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem proj0_member (k : Fin 3) : projValue 0 (a 0 k) = a 0 k := by
  apply PiLp.ext
  intro c
  rcases c with ⟨t,i,k'⟩
  rw [proj0_apply]
  fin_cases t <;> fin_cases i <;> simp [a,e]

theorem proj0_nonmember : projValue 0 (a 1 2) = 0 ∧ a 1 2 ≠ 0 := by
  constructor
  · apply PiLp.ext
    intro c
    rcases c with ⟨t,i,k⟩
    rw [proj0_apply]
    fin_cases t <;> fin_cases i <;> simp [a,e]
  · intro h
    have hc := congrArg (fun x : FieldValue => x (0,(1,2))) h
    norm_num [a,e] at hc

end KerRealTypeIPreparation858
