import Carriers268
set_option autoImplicit false
namespace KWMW268Open286
open Set KWTargetPerturbation KWMW268

/-- Producer-owned openness of the literal chart cube, for every natural k. -/
theorem Q0box_open (k : Nat) : IsOpen (KWMW268.Q0box k) := by
  have ht : IsOpen {p : Point | ∀ j : Fin 3,
      -a k < p (Fin.castSucc j) ∧ p (Fin.castSucc j) < a k} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt (continuous_apply _) continuous_const)
  exact ht.inter ((isOpen_lt continuous_const (continuous_apply 3)).inter
    (isOpen_lt (continuous_apply 3) continuous_const))

end KWMW268Open286
#print axioms KWMW268Open286.Q0box_open
