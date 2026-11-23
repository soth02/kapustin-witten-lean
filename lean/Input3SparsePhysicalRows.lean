import Input3StandardPhysicalJets
open KWTargetPerturbation KWFmu370
set_option autoImplicit false
noncomputable section
namespace Input3RawSymbol

theorem eval_single (j : Fin 24) (a : ℚ) (v : St) :
    rowSum (Pi.single j a) v=(a:ℝ)*KWXprimeU0.flat v j := by
  unfold rowSum
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi;simp [Pi.single_eq_of_ne hi]
  · simp

theorem eval_add (a b : Fin 24 → ℚ) (v : St) : rowSum (a+b) v=rowSum a v+rowSum b v := by
  simp only [rowSum,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

theorem eval_zero (v : St) : rowSum 0 v=0 := by simp [rowSum]

end Input3RawSymbol
