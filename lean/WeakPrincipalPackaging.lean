import A3ConstantPrincipalRows
import WeakScalarData

/-! Finite field-slot packaging of the actual weak principal rows. No
classical derivative of a rough field is taken. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWWeakPrincipal
open KWTargetPerturbation KWRegularityImports KWPrincipalSymbol
open KWA3ConstantPrincipalRows KWA1LocalRows

def fieldSlot (c : Fin 8) (k : Fin 3) : Slot :=
  if h : c.val<4 then (0,⟨c.val,h⟩,k) else (1,⟨c.val-4,by omega⟩,k)

def weakPrincipal (du : Point→Fin 4→Slot→ℝ) (p : Point) (r : Fin 8) (k : Fin 3) : ℝ :=
  ∑i : Fin 4,∑c : Fin 8,symbol i r c*du p i (fieldSlot c k)

theorem weak_principal_actual (du : Point→Fin 4→Slot→ℝ) (p : Point)
    (r : Fin 8) (k : Fin 3) :
    weakPrincipal du p r k=constantPrincipal du p r k := by
  fin_cases r <;>
    simp [weakPrincipal,constantPrincipal,principal,fieldSlot,symbol,symbolInt,
      Matrix.map_apply,Fin.sum_univ_succ] <;> ring

theorem field_slot_connection (i : Fin 4) (k : Fin 3) :
    fieldSlot (Fin.castAdd 4 i) k=(0,i,k) := by
  rcases i with ⟨i,hi⟩
  simp [fieldSlot,hi]

theorem field_slot_higgs (i : Fin 4) (k : Fin 3) :
    fieldSlot (Fin.natAdd 4 i) k=(1,i,k) := by
  rcases i with ⟨i,hi⟩
  simp [fieldSlot]

end KWWeakPrincipal
