import Input1StepBFiniteFormulas
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1StepBOperator

theorem all_lie {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ j, p j := by
  intro j
  fin_cases j <;> assumption

theorem ext_rows {v w : V}
    (h0 : ∀ j, v (0,j) = w (0,j))
    (h1 : ∀ j, v (1,j) = w (1,j))
    (h2 : ∀ j, v (2,j) = w (2,j))
    (h3 : ∀ j, v (3,j) = w (3,j))
    (h4 : ∀ j, v (4,j) = w (4,j))
    (h5 : ∀ j, v (5,j) = w (5,j))
    (h6 : ∀ j, v (6,j) = w (6,j))
    (h7 : ∀ j, v (7,j) = w (7,j)) : v = w := by
  ext ⟨r,j⟩
  fin_cases r <;> first | exact h0 j | exact h1 j | exact h2 j | exact h3 j | exact h4 j | exact h5 j | exact h6 j | exact h7 j
end Input1StepBOperator
