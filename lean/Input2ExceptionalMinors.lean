import Input2PolynomialIdentity
import Input2ExteriorPSD

set_option autoImplicit false
namespace Input2ExceptionalMinors
open Input2IntervalPolynomial

noncomputable def expr1 (r : Fin 4 → Fin 4 → List ℤ) : Formula :=
  (.lit (r 0 0))

theorem eval1 (r : Fin 4 → Fin 4 → List ℤ) (t : ℝ) :
    Formula.real t (expr1 r) = Input2ExteriorModes.minor1 (fun i j => value t (r i j)) := by
  simp only [expr1, Input2ExteriorModes.minor1, Formula.real]

noncomputable def expr2 (r : Fin 4 → Fin 4 → List ℤ) : Formula :=
  (.plus (.times (.lit (r 0 0)) (.lit (r 1 1))) (.neg (.times (.lit (r 0 1)) (.lit (r 0 1)))))

theorem eval2 (r : Fin 4 → Fin 4 → List ℤ) (t : ℝ) :
    Formula.real t (expr2 r) = Input2ExteriorModes.minor2 (fun i j => value t (r i j)) := by
  simp only [expr2, Input2ExteriorModes.minor2, Formula.real]
  ring

noncomputable def expr3 (r : Fin 4 → Fin 4 → List ℤ) : Formula :=
  (.plus (.plus (.times (.lit (r 0 0)) (.plus (.times (.lit (r 1 1)) (.lit (r 2 2))) (.neg (.times (.lit (r 1 2)) (.lit (r 1 2)))))) (.neg (.times (.lit (r 0 1)) (.plus (.times (.lit (r 0 1)) (.lit (r 2 2))) (.neg (.times (.lit (r 1 2)) (.lit (r 0 2)))))))) (.times (.lit (r 0 2)) (.plus (.times (.lit (r 0 1)) (.lit (r 1 2))) (.neg (.times (.lit (r 1 1)) (.lit (r 0 2)))))))

theorem eval3 (r : Fin 4 → Fin 4 → List ℤ) (t : ℝ) :
    Formula.real t (expr3 r) = Input2ExteriorModes.minor3 (fun i j => value t (r i j)) := by
  simp only [expr3, Input2ExteriorModes.minor3, Formula.real]
  ring

noncomputable def expr4 (r : Fin 4 → Fin 4 → List ℤ) : Formula :=
  (.plus (.plus (.plus (.times (.lit (r 0 0)) (.plus (.plus (.times (.lit (r 1 1)) (.plus (.times (.lit (r 2 2)) (.lit (r 3 3))) (.neg (.times (.lit (r 2 3)) (.lit (r 2 3)))))) (.neg (.times (.lit (r 1 2)) (.plus (.times (.lit (r 1 2)) (.lit (r 3 3))) (.neg (.times (.lit (r 2 3)) (.lit (r 1 3)))))))) (.times (.lit (r 1 3)) (.plus (.times (.lit (r 1 2)) (.lit (r 2 3))) (.neg (.times (.lit (r 2 2)) (.lit (r 1 3)))))))) (.neg (.times (.lit (r 0 1)) (.plus (.plus (.times (.lit (r 0 1)) (.plus (.times (.lit (r 2 2)) (.lit (r 3 3))) (.neg (.times (.lit (r 2 3)) (.lit (r 2 3)))))) (.neg (.times (.lit (r 1 2)) (.plus (.times (.lit (r 0 2)) (.lit (r 3 3))) (.neg (.times (.lit (r 2 3)) (.lit (r 0 3)))))))) (.times (.lit (r 1 3)) (.plus (.times (.lit (r 0 2)) (.lit (r 2 3))) (.neg (.times (.lit (r 2 2)) (.lit (r 0 3)))))))))) (.times (.lit (r 0 2)) (.plus (.plus (.times (.lit (r 0 1)) (.plus (.times (.lit (r 1 2)) (.lit (r 3 3))) (.neg (.times (.lit (r 2 3)) (.lit (r 1 3)))))) (.neg (.times (.lit (r 1 1)) (.plus (.times (.lit (r 0 2)) (.lit (r 3 3))) (.neg (.times (.lit (r 2 3)) (.lit (r 0 3)))))))) (.times (.lit (r 1 3)) (.plus (.times (.lit (r 0 2)) (.lit (r 1 3))) (.neg (.times (.lit (r 1 2)) (.lit (r 0 3))))))))) (.neg (.times (.lit (r 0 3)) (.plus (.plus (.times (.lit (r 0 1)) (.plus (.times (.lit (r 1 2)) (.lit (r 2 3))) (.neg (.times (.lit (r 2 2)) (.lit (r 1 3)))))) (.neg (.times (.lit (r 1 1)) (.plus (.times (.lit (r 0 2)) (.lit (r 2 3))) (.neg (.times (.lit (r 2 2)) (.lit (r 0 3)))))))) (.times (.lit (r 1 2)) (.plus (.times (.lit (r 0 2)) (.lit (r 1 3))) (.neg (.times (.lit (r 1 2)) (.lit (r 0 3))))))))))

theorem eval4 (r : Fin 4 → Fin 4 → List ℤ) (t : ℝ) :
    Formula.real t (expr4 r) = Input2ExteriorModes.minor4 (fun i j => value t (r i j)) := by
  simp only [expr4, Input2ExteriorModes.minor4, Formula.real]
  ring

end Input2ExceptionalMinors
