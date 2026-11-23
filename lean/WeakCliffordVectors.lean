import WeakEntryComponents
import WeakPrincipalPackaging
import DiracLeftIdentity

/-! Actual 24-component Euclidean field and eight-row principal conventions.
No derivative of a rough field is taken by `weakGradient`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWWeakClifford
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3CoreIBP
open KWA3EuclideanCoordinates KWWeakEntry KWWeakPrincipal KWPrincipalSymbol
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

abbrev EuclideanRows := EuclideanSpace ℝ (Fin 8 × Fin 3)

def slotOfField (a : FieldIndex) : Slot :=
  (if a.1 then 0 else 1,a.2.1,a.2.2)

def fieldIndex (c : Fin 8) (k : Fin 3) : FieldIndex :=
  if h : c.val<4 then (true,⟨c.val,h⟩,k) else (false,⟨c.val-4,by omega⟩,k)

def fieldPack (v : EuclideanState) : EuclideanRows :=
  (WithLp.equiv 2 ((Fin 8 × Fin 3)→ℝ)).symm (fun a=>v (fieldIndex a.1 a.2))

def rowsPack (v : Fin 8→Fin 3→ℝ) : EuclideanRows :=
  (WithLp.equiv 2 ((Fin 8 × Fin 3)→ℝ)).symm (fun a=>v a.1 a.2)

def fieldVector (v : Correction) (p : Point) : EuclideanState :=
  euclideanState (correctionValue v p)

def actualForce (B v : Correction) (p : Point) : EuclideanRows :=
  -rowsPack (KWA3ConstantPrincipalRows.physicalCoefficient B p (correctionValue v p) +
    KWA2QuadraticAlgebra.bilinear (correctionValue v p) (correctionValue v p) +
    KWA3ConstantPrincipalRows.physicalForcing B p)

def weakGradient (dv : Point→Fin 4→Slot→ℝ) (p : Point) (i : Fin 4) : EuclideanState :=
  (WithLp.equiv 2 (FieldIndex→ℝ)).symm (fun a=>dv p i (slotOfField a))

def vectorDerivative (phi : Point→EuclideanState) (i : Fin 4) (p : Point) : EuclideanState :=
  (WithLp.equiv 2 (FieldIndex→ℝ)).symm (fun a=>D (fun q=>phi q a) i p)

def symbolAction (i : Fin 4) (v : EuclideanRows) : EuclideanRows :=
  rowsPack (fun r k=>∑c : Fin 8,symbol i r c*v (c,k))

def principalVec (J : Fin 4→EuclideanState) : EuclideanRows :=
  ∑i : Fin 4,symbolAction i (fieldPack (J i))

def dirac (phi : Point→EuclideanState) (p : Point) : EuclideanRows :=
  principalVec (fun i=>vectorDerivative phi i p)

def VectorTest (phi : Point→EuclideanState) : Prop :=
  ∀a : FieldIndex,scalarTest (fun p=>phi p a)

@[simp] theorem slotOfField_fieldIndex (c : Fin 8) (k : Fin 3) :
    slotOfField (fieldIndex c k)=fieldSlot c k := by
  fin_cases c <;> simp [slotOfField,fieldIndex,euclideanSlot,fieldSlot]

@[simp] theorem fieldPack_weakGradient (dv : Point→Fin 4→Slot→ℝ)
    (p : Point) (i : Fin 4) (c : Fin 8) (k : Fin 3) :
    fieldPack (weakGradient dv p i) (c,k)=dv p i (fieldSlot c k) := by
  change dv p i (slotOfField (fieldIndex c k))=_
  rw [slotOfField_fieldIndex]

theorem principalVec_actual (dv : Point→Fin 4→Slot→ℝ) (p : Point) :
    principalVec (weakGradient dv p)=rowsPack (KWA3ConstantPrincipalRows.constantPrincipal dv p) := by
  ext ⟨r,k⟩
  change (∑i : Fin 4,symbolAction i (fieldPack (weakGradient dv p i))) (r,k)=_
  simp only [Finset.sum_apply,symbolAction,rowsPack,
    fieldPack_weakGradient]
  exact weak_principal_actual dv p r k

theorem fieldPack_inner (u v : EuclideanState) :
    ⟪fieldPack u,fieldPack v⟫_ℝ=⟪u,v⟫_ℝ := by
  simp [PiLp.inner_apply,fieldPack,fieldIndex,euclideanSlot,fieldSlot,
    Fintype.sum_prod_type,Fin.sum_univ_succ,FieldIndex]
  ring

theorem fieldPack_norm (v : EuclideanState) : ‖fieldPack v‖=‖v‖ := by
  have h := fieldPack_inner v v
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (fieldPack v),norm_nonneg v]

theorem symbolAction_inner (i : Fin 4) (u v : EuclideanRows) :
    ⟪symbolAction i u,symbolAction i v⟫_ℝ=⟪u,v⟫_ℝ := by
  fin_cases i <;>
    simp [PiLp.inner_apply,symbolAction,rowsPack,symbol,symbolInt,
      Matrix.map_apply,Fintype.sum_prod_type,Fin.sum_univ_succ] <;> ring

theorem symbolAction_norm (i : Fin 4) (v : EuclideanRows) :
    ‖symbolAction i v‖=‖v‖ := by
  have h := symbolAction_inner i v v
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (symbolAction i v),norm_nonneg v]

theorem principalVec_norm (J : Fin 4→EuclideanState) :
    ‖principalVec J‖≤2*Real.sqrt (∑i : Fin 4,‖J i‖^2) := by
  have hs : 0≤∑i : Fin 4,‖J i‖^2 := Finset.sum_nonneg fun i _=>sq_nonneg _
  have ht : ‖principalVec J‖≤∑i : Fin 4,‖J i‖ := by
    calc
      _≤∑i : Fin 4,‖symbolAction i (fieldPack (J i))‖ := norm_sum_le _ _
      _= _ := by simp only [symbolAction_norm,fieldPack_norm]
  have hsq : (∑i : Fin 4,‖J i‖)^2≤4*(∑i : Fin 4,‖J i‖^2) := by
    norm_num [Fin.sum_univ_succ]
    change (‖J 0‖+(‖J 1‖+(‖J 2‖+‖J 3‖)))^2≤
      4*(‖J 0‖^2+(‖J 1‖^2+(‖J 2‖^2+‖J 3‖^2)))
    nlinarith [sq_nonneg (‖J 0‖-‖J 1‖),sq_nonneg (‖J 0‖-‖J 2‖),
      sq_nonneg (‖J 0‖-‖J 3‖),sq_nonneg (‖J 1‖-‖J 2‖),
      sq_nonneg (‖J 1‖-‖J 3‖),sq_nonneg (‖J 2‖-‖J 3‖)]
  have hr := Real.sq_sqrt hs
  have hn : 0≤∑i : Fin 4,‖J i‖ := Finset.sum_nonneg fun i _=>norm_nonneg _
  have hb : (∑i : Fin 4,‖J i‖)≤2*Real.sqrt (∑i : Fin 4,‖J i‖^2) := by
    nlinarith [Real.sqrt_nonneg (∑i : Fin 4,‖J i‖^2)]
  exact ht.trans hb

end KWWeakClifford
