import Definitions608R277
set_option autoImplicit false
namespace KWHx608
open KWSzaHtail258 KWSeamm280
open scoped ContDiff
theorem test_zero603 : Test603 (0 : X3 → CValue) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · change IsCompact (closure {x : X3 | (0 : CValue) ≠ 0})
    simp
  · change closure {x : X3 | (0 : CValue) ≠ 0} ⊆ _
    simp
theorem test_const_reject603 :
    ¬ Test603 (fun _ : X3 => (fun _ : Fin 8 × Fin 3 => (1 : ℂ) : CValue)) := by
  intro h
  have hh := h.2.2
  have hz : (0 : X3) ∈ tsupport (fun _ : X3 => (fun _ : Fin 8 × Fin 3 => (1 : ℂ) : CValue)) := by
    apply subset_closure
    change (fun _ : Fin 8 × Fin 3 => (1 : ℂ) : CValue) ≠ 0
    intro he
    have hc := congrArg (fun z : CValue => z (0,0)) he
    norm_num at hc
  have := hh hz
  norm_num at this
end KWHx608
