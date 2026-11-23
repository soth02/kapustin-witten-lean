import S57R656Coeff
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open scoped Matrix BigOperators
namespace S57R656
private theorem rat_cast_ite (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  by_cases h : p <;> simp [h]
theorem rc0_0 : ∀ t : Fin 48, rCj 0 0 t = (if t = 0 then (-25061/1000000 : ℚ) else 0) + (if t = 9 then (27071/250000 : ℚ) else 0) + (if t = 14 then (-22527/200000 : ℚ) else 0) + (if t = 16 then (22527/200000 : ℚ) else 0) + (if t = 27 then (25061/1000000 : ℚ) else 0) + (if t = 37 then (-22527/200000 : ℚ) else 0) + (if t = 41 then (-22527/200000 : ℚ) else 0) + (if t = 42 then (27071/250000 : ℚ) else 0) := by decide +kernel
theorem c0_0 (t : Fin 48) : Cj 0 0 t = (if t = 0 then (-25061/1000000 : ℝ) else 0) + (if t = 9 then (27071/250000 : ℝ) else 0) + (if t = 14 then (-22527/200000 : ℝ) else 0) + (if t = 16 then (22527/200000 : ℝ) else 0) + (if t = 27 then (25061/1000000 : ℝ) else 0) + (if t = 37 then (-22527/200000 : ℝ) else 0) + (if t = 41 then (-22527/200000 : ℝ) else 0) + (if t = 42 then (27071/250000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_0]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_1 : ∀ t : Fin 48, rCj 1 0 t = (if t = 0 then (59509/1000000 : ℚ) else 0) + (if t = 9 then (-214281/1000000 : ℚ) else 0) + (if t = 14 then (4213/62500 : ℚ) else 0) + (if t = 16 then (-4213/62500 : ℚ) else 0) + (if t = 27 then (-59509/1000000 : ℚ) else 0) + (if t = 37 then (4213/62500 : ℚ) else 0) + (if t = 41 then (4213/62500 : ℚ) else 0) + (if t = 42 then (-214281/1000000 : ℚ) else 0) := by decide +kernel
theorem c0_1 (t : Fin 48) : Cj 1 0 t = (if t = 0 then (59509/1000000 : ℝ) else 0) + (if t = 9 then (-214281/1000000 : ℝ) else 0) + (if t = 14 then (4213/62500 : ℝ) else 0) + (if t = 16 then (-4213/62500 : ℝ) else 0) + (if t = 27 then (-59509/1000000 : ℝ) else 0) + (if t = 37 then (4213/62500 : ℝ) else 0) + (if t = 41 then (4213/62500 : ℝ) else 0) + (if t = 42 then (-214281/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_1]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_2 : ∀ t : Fin 48, rCj 2 0 t = (if t = 0 then (26619/1000000 : ℚ) else 0) + (if t = 9 then (-33713/1000000 : ℚ) else 0) + (if t = 14 then (5047/500000 : ℚ) else 0) + (if t = 16 then (-5047/500000 : ℚ) else 0) + (if t = 27 then (-26619/1000000 : ℚ) else 0) + (if t = 37 then (5047/500000 : ℚ) else 0) + (if t = 41 then (5047/500000 : ℚ) else 0) + (if t = 42 then (-33713/1000000 : ℚ) else 0) := by decide +kernel
theorem c0_2 (t : Fin 48) : Cj 2 0 t = (if t = 0 then (26619/1000000 : ℝ) else 0) + (if t = 9 then (-33713/1000000 : ℝ) else 0) + (if t = 14 then (5047/500000 : ℝ) else 0) + (if t = 16 then (-5047/500000 : ℝ) else 0) + (if t = 27 then (-26619/1000000 : ℝ) else 0) + (if t = 37 then (5047/500000 : ℝ) else 0) + (if t = 41 then (5047/500000 : ℝ) else 0) + (if t = 42 then (-33713/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_2]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_3 : ∀ t : Fin 48, rCj 3 0 t = (if t = 0 then (12507/1000000 : ℚ) else 0) + (if t = 9 then (-59857/1000000 : ℚ) else 0) + (if t = 14 then (44533/1000000 : ℚ) else 0) + (if t = 16 then (-44533/1000000 : ℚ) else 0) + (if t = 27 then (-12507/1000000 : ℚ) else 0) + (if t = 37 then (44533/1000000 : ℚ) else 0) + (if t = 41 then (44533/1000000 : ℚ) else 0) + (if t = 42 then (-59857/1000000 : ℚ) else 0) := by decide +kernel
theorem c0_3 (t : Fin 48) : Cj 3 0 t = (if t = 0 then (12507/1000000 : ℝ) else 0) + (if t = 9 then (-59857/1000000 : ℝ) else 0) + (if t = 14 then (44533/1000000 : ℝ) else 0) + (if t = 16 then (-44533/1000000 : ℝ) else 0) + (if t = 27 then (-12507/1000000 : ℝ) else 0) + (if t = 37 then (44533/1000000 : ℝ) else 0) + (if t = 41 then (44533/1000000 : ℝ) else 0) + (if t = 42 then (-59857/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_3]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_4 : ∀ t : Fin 48, rCj 4 0 t = (if t = 0 then (-1167/250000 : ℚ) else 0) + (if t = 9 then (72843/1000000 : ℚ) else 0) + (if t = 14 then (-16459/1000000 : ℚ) else 0) + (if t = 16 then (16459/1000000 : ℚ) else 0) + (if t = 27 then (1167/250000 : ℚ) else 0) + (if t = 37 then (-16459/1000000 : ℚ) else 0) + (if t = 41 then (-16459/1000000 : ℚ) else 0) + (if t = 42 then (72843/1000000 : ℚ) else 0) := by decide +kernel
theorem c0_4 (t : Fin 48) : Cj 4 0 t = (if t = 0 then (-1167/250000 : ℝ) else 0) + (if t = 9 then (72843/1000000 : ℝ) else 0) + (if t = 14 then (-16459/1000000 : ℝ) else 0) + (if t = 16 then (16459/1000000 : ℝ) else 0) + (if t = 27 then (1167/250000 : ℝ) else 0) + (if t = 37 then (-16459/1000000 : ℝ) else 0) + (if t = 41 then (-16459/1000000 : ℝ) else 0) + (if t = 42 then (72843/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_4]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_5 : ∀ t : Fin 48, rCj 5 0 t = (if t = 0 then (-3943/1000000 : ℚ) else 0) + (if t = 9 then (2577/100000 : ℚ) else 0) + (if t = 14 then (5393/1000000 : ℚ) else 0) + (if t = 16 then (-5393/1000000 : ℚ) else 0) + (if t = 27 then (3943/1000000 : ℚ) else 0) + (if t = 37 then (5393/1000000 : ℚ) else 0) + (if t = 41 then (5393/1000000 : ℚ) else 0) + (if t = 42 then (2577/100000 : ℚ) else 0) := by decide +kernel
theorem c0_5 (t : Fin 48) : Cj 5 0 t = (if t = 0 then (-3943/1000000 : ℝ) else 0) + (if t = 9 then (2577/100000 : ℝ) else 0) + (if t = 14 then (5393/1000000 : ℝ) else 0) + (if t = 16 then (-5393/1000000 : ℝ) else 0) + (if t = 27 then (3943/1000000 : ℝ) else 0) + (if t = 37 then (5393/1000000 : ℝ) else 0) + (if t = 41 then (5393/1000000 : ℝ) else 0) + (if t = 42 then (2577/100000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_5]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_6 : ∀ t : Fin 48, rCj 6 0 t = (if t = 0 then (-98/15625 : ℚ) else 0) + (if t = 9 then (48439/1000000 : ℚ) else 0) + (if t = 14 then (-863/125000 : ℚ) else 0) + (if t = 16 then (863/125000 : ℚ) else 0) + (if t = 27 then (98/15625 : ℚ) else 0) + (if t = 37 then (-863/125000 : ℚ) else 0) + (if t = 41 then (-863/125000 : ℚ) else 0) + (if t = 42 then (48439/1000000 : ℚ) else 0) := by decide +kernel
theorem c0_6 (t : Fin 48) : Cj 6 0 t = (if t = 0 then (-98/15625 : ℝ) else 0) + (if t = 9 then (48439/1000000 : ℝ) else 0) + (if t = 14 then (-863/125000 : ℝ) else 0) + (if t = 16 then (863/125000 : ℝ) else 0) + (if t = 27 then (98/15625 : ℝ) else 0) + (if t = 37 then (-863/125000 : ℝ) else 0) + (if t = 41 then (-863/125000 : ℝ) else 0) + (if t = 42 then (48439/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_6]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc0_7 : ∀ t : Fin 48, rCj 7 0 t = (if t = 0 then (-1241/250000 : ℚ) else 0) + (if t = 9 then (30411/1000000 : ℚ) else 0) + (if t = 14 then (1451/1000000 : ℚ) else 0) + (if t = 16 then (-1451/1000000 : ℚ) else 0) + (if t = 27 then (1241/250000 : ℚ) else 0) + (if t = 37 then (1451/1000000 : ℚ) else 0) + (if t = 41 then (1451/1000000 : ℚ) else 0) + (if t = 42 then (30411/1000000 : ℚ) else 0) := by decide +kernel
theorem c0_7 (t : Fin 48) : Cj 7 0 t = (if t = 0 then (-1241/250000 : ℝ) else 0) + (if t = 9 then (30411/1000000 : ℝ) else 0) + (if t = 14 then (1451/1000000 : ℝ) else 0) + (if t = 16 then (-1451/1000000 : ℝ) else 0) + (if t = 27 then (1241/250000 : ℝ) else 0) + (if t = 37 then (1451/1000000 : ℝ) else 0) + (if t = 41 then (1451/1000000 : ℝ) else 0) + (if t = 42 then (30411/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc0_7]
  simp only [Rat.cast_add, rat_cast_ite, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
noncomputable def a0_0 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-25061/1000000 : ℝ) + (e z)^1*(d z)^6*(59509/1000000 : ℝ) + (e z)^2*(d z)^5*(26619/1000000 : ℝ) + (e z)^3*(d z)^4*(12507/1000000 : ℝ) + (e z)^4*(d z)^3*(-1167/250000 : ℝ) + (e z)^5*(d z)^2*(-3943/1000000 : ℝ) + (e z)^6*(d z)^1*(-98/15625 : ℝ) + (e z)^7*(d z)^0*(-1241/250000 : ℝ)
noncomputable def v0_0 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(59509/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(26619/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(12507/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-1167/250000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-3943/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-98/15625 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1241/250000 : ℝ)
noncomputable def a0_1 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(27071/250000 : ℝ) + (e z)^1*(d z)^6*(-214281/1000000 : ℝ) + (e z)^2*(d z)^5*(-33713/1000000 : ℝ) + (e z)^3*(d z)^4*(-59857/1000000 : ℝ) + (e z)^4*(d z)^3*(72843/1000000 : ℝ) + (e z)^5*(d z)^2*(2577/100000 : ℝ) + (e z)^6*(d z)^1*(48439/1000000 : ℝ) + (e z)^7*(d z)^0*(30411/1000000 : ℝ)
noncomputable def v0_1 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-214281/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-33713/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-59857/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(72843/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(2577/100000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(48439/1000000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(30411/1000000 : ℝ)
noncomputable def a0_2 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-22527/200000 : ℝ) + (e z)^1*(d z)^6*(4213/62500 : ℝ) + (e z)^2*(d z)^5*(5047/500000 : ℝ) + (e z)^3*(d z)^4*(44533/1000000 : ℝ) + (e z)^4*(d z)^3*(-16459/1000000 : ℝ) + (e z)^5*(d z)^2*(5393/1000000 : ℝ) + (e z)^6*(d z)^1*(-863/125000 : ℝ) + (e z)^7*(d z)^0*(1451/1000000 : ℝ)
noncomputable def v0_2 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(1451/1000000 : ℝ)
noncomputable def a0_3 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(22527/200000 : ℝ) + (e z)^1*(d z)^6*(-4213/62500 : ℝ) + (e z)^2*(d z)^5*(-5047/500000 : ℝ) + (e z)^3*(d z)^4*(-44533/1000000 : ℝ) + (e z)^4*(d z)^3*(16459/1000000 : ℝ) + (e z)^5*(d z)^2*(-5393/1000000 : ℝ) + (e z)^6*(d z)^1*(863/125000 : ℝ) + (e z)^7*(d z)^0*(-1451/1000000 : ℝ)
noncomputable def v0_3 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1451/1000000 : ℝ)
noncomputable def a0_4 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(25061/1000000 : ℝ) + (e z)^1*(d z)^6*(-59509/1000000 : ℝ) + (e z)^2*(d z)^5*(-26619/1000000 : ℝ) + (e z)^3*(d z)^4*(-12507/1000000 : ℝ) + (e z)^4*(d z)^3*(1167/250000 : ℝ) + (e z)^5*(d z)^2*(3943/1000000 : ℝ) + (e z)^6*(d z)^1*(98/15625 : ℝ) + (e z)^7*(d z)^0*(1241/250000 : ℝ)
noncomputable def v0_4 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-59509/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-26619/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-12507/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(1167/250000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(3943/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(98/15625 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(1241/250000 : ℝ)
noncomputable def a0_5 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-22527/200000 : ℝ) + (e z)^1*(d z)^6*(4213/62500 : ℝ) + (e z)^2*(d z)^5*(5047/500000 : ℝ) + (e z)^3*(d z)^4*(44533/1000000 : ℝ) + (e z)^4*(d z)^3*(-16459/1000000 : ℝ) + (e z)^5*(d z)^2*(5393/1000000 : ℝ) + (e z)^6*(d z)^1*(-863/125000 : ℝ) + (e z)^7*(d z)^0*(1451/1000000 : ℝ)
noncomputable def v0_5 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(1451/1000000 : ℝ)
noncomputable def a0_6 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-22527/200000 : ℝ) + (e z)^1*(d z)^6*(4213/62500 : ℝ) + (e z)^2*(d z)^5*(5047/500000 : ℝ) + (e z)^3*(d z)^4*(44533/1000000 : ℝ) + (e z)^4*(d z)^3*(-16459/1000000 : ℝ) + (e z)^5*(d z)^2*(5393/1000000 : ℝ) + (e z)^6*(d z)^1*(-863/125000 : ℝ) + (e z)^7*(d z)^0*(1451/1000000 : ℝ)
noncomputable def v0_6 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(1451/1000000 : ℝ)
noncomputable def a0_7 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(27071/250000 : ℝ) + (e z)^1*(d z)^6*(-214281/1000000 : ℝ) + (e z)^2*(d z)^5*(-33713/1000000 : ℝ) + (e z)^3*(d z)^4*(-59857/1000000 : ℝ) + (e z)^4*(d z)^3*(72843/1000000 : ℝ) + (e z)^5*(d z)^2*(2577/100000 : ℝ) + (e z)^6*(d z)^1*(48439/1000000 : ℝ) + (e z)^7*(d z)^0*(30411/1000000 : ℝ)
noncomputable def v0_7 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-214281/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-33713/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-59857/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(72843/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(2577/100000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(48439/1000000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(30411/1000000 : ℝ)
theorem arow0_at_0 (z : ℝ) : A48 z 0 0 = a0_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_1 (z : ℝ) : A48 z 0 1 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_2 (z : ℝ) : A48 z 0 2 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_3 (z : ℝ) : A48 z 0 3 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_4 (z : ℝ) : A48 z 0 4 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_5 (z : ℝ) : A48 z 0 5 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_6 (z : ℝ) : A48 z 0 6 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_7 (z : ℝ) : A48 z 0 7 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_8 (z : ℝ) : A48 z 0 8 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_9 (z : ℝ) : A48 z 0 9 = a0_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_10 (z : ℝ) : A48 z 0 10 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_11 (z : ℝ) : A48 z 0 11 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_12 (z : ℝ) : A48 z 0 12 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_13 (z : ℝ) : A48 z 0 13 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_14 (z : ℝ) : A48 z 0 14 = a0_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_15 (z : ℝ) : A48 z 0 15 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_16 (z : ℝ) : A48 z 0 16 = a0_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_17 (z : ℝ) : A48 z 0 17 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_18 (z : ℝ) : A48 z 0 18 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_19 (z : ℝ) : A48 z 0 19 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_20 (z : ℝ) : A48 z 0 20 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_21 (z : ℝ) : A48 z 0 21 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_22 (z : ℝ) : A48 z 0 22 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_23 (z : ℝ) : A48 z 0 23 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_24 (z : ℝ) : A48 z 0 24 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_25 (z : ℝ) : A48 z 0 25 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_26 (z : ℝ) : A48 z 0 26 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_27 (z : ℝ) : A48 z 0 27 = a0_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_28 (z : ℝ) : A48 z 0 28 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_29 (z : ℝ) : A48 z 0 29 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_30 (z : ℝ) : A48 z 0 30 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_31 (z : ℝ) : A48 z 0 31 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_32 (z : ℝ) : A48 z 0 32 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_33 (z : ℝ) : A48 z 0 33 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_34 (z : ℝ) : A48 z 0 34 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_35 (z : ℝ) : A48 z 0 35 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_36 (z : ℝ) : A48 z 0 36 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_37 (z : ℝ) : A48 z 0 37 = a0_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_38 (z : ℝ) : A48 z 0 38 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_39 (z : ℝ) : A48 z 0 39 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_40 (z : ℝ) : A48 z 0 40 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_41 (z : ℝ) : A48 z 0 41 = a0_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_42 (z : ℝ) : A48 z 0 42 = a0_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_43 (z : ℝ) : A48 z 0 43 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_44 (z : ℝ) : A48 z 0 44 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_45 (z : ℝ) : A48 z 0 45 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_46 (z : ℝ) : A48 z 0 46 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0_at_47 (z : ℝ) : A48 z 0 47 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow0 (z : ℝ) (t : Fin 48) : A48 z 0 t = (if t = 0 then a0_0 z else 0) + (if t = 9 then a0_1 z else 0) + (if t = 14 then a0_2 z else 0) + (if t = 16 then a0_3 z else 0) + (if t = 27 then a0_4 z else 0) + (if t = 37 then a0_5 z else 0) + (if t = 41 then a0_6 z else 0) + (if t = 42 then a0_7 z else 0) := by
  fin_cases t
  · change A48 z 0 0 = _
    rw [arow0_at_0]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 1 = _
    rw [arow0_at_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 2 = _
    rw [arow0_at_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 3 = _
    rw [arow0_at_3]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 4 = _
    rw [arow0_at_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 5 = _
    rw [arow0_at_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 6 = _
    rw [arow0_at_6]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 7 = _
    rw [arow0_at_7]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 8 = _
    rw [arow0_at_8]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 9 = _
    rw [arow0_at_9]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 10 = _
    rw [arow0_at_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 11 = _
    rw [arow0_at_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 12 = _
    rw [arow0_at_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 13 = _
    rw [arow0_at_13]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 14 = _
    rw [arow0_at_14]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 15 = _
    rw [arow0_at_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 16 = _
    rw [arow0_at_16]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 17 = _
    rw [arow0_at_17]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 18 = _
    rw [arow0_at_18]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 19 = _
    rw [arow0_at_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 20 = _
    rw [arow0_at_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 21 = _
    rw [arow0_at_21]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 22 = _
    rw [arow0_at_22]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 23 = _
    rw [arow0_at_23]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 24 = _
    rw [arow0_at_24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 25 = _
    rw [arow0_at_25]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 26 = _
    rw [arow0_at_26]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 27 = _
    rw [arow0_at_27]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 28 = _
    rw [arow0_at_28]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 29 = _
    rw [arow0_at_29]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 30 = _
    rw [arow0_at_30]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 31 = _
    rw [arow0_at_31]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 32 = _
    rw [arow0_at_32]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 33 = _
    rw [arow0_at_33]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 34 = _
    rw [arow0_at_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 35 = _
    rw [arow0_at_35]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 36 = _
    rw [arow0_at_36]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 37 = _
    rw [arow0_at_37]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 38 = _
    rw [arow0_at_38]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 39 = _
    rw [arow0_at_39]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 40 = _
    rw [arow0_at_40]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 41 = _
    rw [arow0_at_41]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 42 = _
    rw [arow0_at_42]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 43 = _
    rw [arow0_at_43]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 44 = _
    rw [arow0_at_44]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 45 = _
    rw [arow0_at_45]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 46 = _
    rw [arow0_at_46]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 0 47 = _
    rw [arow0_at_47]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem vrow0_at_0 (z : ℝ) : B48 z 0 0 = v0_0 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_1 (z : ℝ) : B48 z 0 1 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_2 (z : ℝ) : B48 z 0 2 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_3 (z : ℝ) : B48 z 0 3 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_4 (z : ℝ) : B48 z 0 4 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_5 (z : ℝ) : B48 z 0 5 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_6 (z : ℝ) : B48 z 0 6 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_7 (z : ℝ) : B48 z 0 7 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_8 (z : ℝ) : B48 z 0 8 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_9 (z : ℝ) : B48 z 0 9 = v0_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_10 (z : ℝ) : B48 z 0 10 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_11 (z : ℝ) : B48 z 0 11 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_12 (z : ℝ) : B48 z 0 12 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_13 (z : ℝ) : B48 z 0 13 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_14 (z : ℝ) : B48 z 0 14 = v0_2 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_15 (z : ℝ) : B48 z 0 15 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_16 (z : ℝ) : B48 z 0 16 = v0_3 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_17 (z : ℝ) : B48 z 0 17 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_18 (z : ℝ) : B48 z 0 18 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_19 (z : ℝ) : B48 z 0 19 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_20 (z : ℝ) : B48 z 0 20 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_21 (z : ℝ) : B48 z 0 21 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_22 (z : ℝ) : B48 z 0 22 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_23 (z : ℝ) : B48 z 0 23 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_24 (z : ℝ) : B48 z 0 24 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_25 (z : ℝ) : B48 z 0 25 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_26 (z : ℝ) : B48 z 0 26 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_27 (z : ℝ) : B48 z 0 27 = v0_4 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_28 (z : ℝ) : B48 z 0 28 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_29 (z : ℝ) : B48 z 0 29 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_30 (z : ℝ) : B48 z 0 30 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_31 (z : ℝ) : B48 z 0 31 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_32 (z : ℝ) : B48 z 0 32 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_33 (z : ℝ) : B48 z 0 33 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_34 (z : ℝ) : B48 z 0 34 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_35 (z : ℝ) : B48 z 0 35 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_36 (z : ℝ) : B48 z 0 36 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_37 (z : ℝ) : B48 z 0 37 = v0_5 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_38 (z : ℝ) : B48 z 0 38 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_39 (z : ℝ) : B48 z 0 39 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_40 (z : ℝ) : B48 z 0 40 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_41 (z : ℝ) : B48 z 0 41 = v0_6 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_42 (z : ℝ) : B48 z 0 42 = v0_7 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_43 (z : ℝ) : B48 z 0 43 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_44 (z : ℝ) : B48 z 0 44 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_45 (z : ℝ) : B48 z 0 45 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_46 (z : ℝ) : B48 z 0 46 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0_at_47 (z : ℝ) : B48 z 0 47 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]
  norm_num [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow0 (z : ℝ) (t : Fin 48) : B48 z 0 t = (if t = 0 then v0_0 z else 0) + (if t = 9 then v0_1 z else 0) + (if t = 14 then v0_2 z else 0) + (if t = 16 then v0_3 z else 0) + (if t = 27 then v0_4 z else 0) + (if t = 37 then v0_5 z else 0) + (if t = 41 then v0_6 z else 0) + (if t = 42 then v0_7 z else 0) := by
  fin_cases t
  · change B48 z 0 0 = _
    rw [vrow0_at_0]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 1 = _
    rw [vrow0_at_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 2 = _
    rw [vrow0_at_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 3 = _
    rw [vrow0_at_3]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 4 = _
    rw [vrow0_at_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 5 = _
    rw [vrow0_at_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 6 = _
    rw [vrow0_at_6]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 7 = _
    rw [vrow0_at_7]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 8 = _
    rw [vrow0_at_8]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 9 = _
    rw [vrow0_at_9]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 10 = _
    rw [vrow0_at_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 11 = _
    rw [vrow0_at_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 12 = _
    rw [vrow0_at_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 13 = _
    rw [vrow0_at_13]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 14 = _
    rw [vrow0_at_14]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 15 = _
    rw [vrow0_at_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 16 = _
    rw [vrow0_at_16]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 17 = _
    rw [vrow0_at_17]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 18 = _
    rw [vrow0_at_18]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 19 = _
    rw [vrow0_at_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 20 = _
    rw [vrow0_at_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 21 = _
    rw [vrow0_at_21]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 22 = _
    rw [vrow0_at_22]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 23 = _
    rw [vrow0_at_23]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 24 = _
    rw [vrow0_at_24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 25 = _
    rw [vrow0_at_25]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 26 = _
    rw [vrow0_at_26]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 27 = _
    rw [vrow0_at_27]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 28 = _
    rw [vrow0_at_28]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 29 = _
    rw [vrow0_at_29]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 30 = _
    rw [vrow0_at_30]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 31 = _
    rw [vrow0_at_31]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 32 = _
    rw [vrow0_at_32]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 33 = _
    rw [vrow0_at_33]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 34 = _
    rw [vrow0_at_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 35 = _
    rw [vrow0_at_35]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 36 = _
    rw [vrow0_at_36]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 37 = _
    rw [vrow0_at_37]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 38 = _
    rw [vrow0_at_38]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 39 = _
    rw [vrow0_at_39]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 40 = _
    rw [vrow0_at_40]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 41 = _
    rw [vrow0_at_41]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 42 = _
    rw [vrow0_at_42]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 43 = _
    rw [vrow0_at_43]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 44 = _
    rw [vrow0_at_44]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 45 = _
    rw [vrow0_at_45]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 46 = _
    rw [vrow0_at_46]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 0 47 = _
    rw [vrow0_at_47]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem A48_symm (z : ℝ) (i j : Fin 48) : A48 z i j = A48 z j i := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Cj_symm]

theorem aa00 (z : ℝ) : (A48 z * A48 z) 0 0 =
a0_0 z * a0_0 z + a0_1 z * a0_1 z + a0_2 z * a0_2 z + a0_3 z * a0_3 z + a0_4 z * a0_4 z + a0_5 z * a0_5 z + a0_6 z * a0_6 z + a0_7 z * a0_7 z := by
  rw [Matrix.mul_apply]
  simp only [A48_symm z _ 0]
  simp only [arow0, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
end S57R656
