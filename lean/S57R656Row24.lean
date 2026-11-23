import S57R656Diagonal
set_option autoImplicit false
open scoped Matrix BigOperators
namespace S57R656
private theorem cast_ite24 (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  by_cases h : p <;> simp [h]
theorem rc24_0 : ∀ t : Fin 48, rCj 0 24 t = (if t=3 then (-25061/1000000 : ℚ) else 0) + (if t=13 then (22527/200000 : ℚ) else 0) + (if t=17 then (22527/200000 : ℚ) else 0) + (if t=18 then (-27071/250000 : ℚ) else 0) + (if t=24 then (-25061/1000000 : ℚ) else 0) + (if t=33 then (27071/250000 : ℚ) else 0) + (if t=38 then (-22527/200000 : ℚ) else 0) + (if t=40 then (22527/200000 : ℚ) else 0) := by decide +kernel
theorem c24_0 (t : Fin 48) : Cj 0 24 t = (if t=3 then (-25061/1000000 : ℝ) else 0) + (if t=13 then (22527/200000 : ℝ) else 0) + (if t=17 then (22527/200000 : ℝ) else 0) + (if t=18 then (-27071/250000 : ℝ) else 0) + (if t=24 then (-25061/1000000 : ℝ) else 0) + (if t=33 then (27071/250000 : ℝ) else 0) + (if t=38 then (-22527/200000 : ℝ) else 0) + (if t=40 then (22527/200000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_0]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_1 : ∀ t : Fin 48, rCj 1 24 t = (if t=3 then (59509/1000000 : ℚ) else 0) + (if t=13 then (-4213/62500 : ℚ) else 0) + (if t=17 then (-4213/62500 : ℚ) else 0) + (if t=18 then (214281/1000000 : ℚ) else 0) + (if t=24 then (59509/1000000 : ℚ) else 0) + (if t=33 then (-214281/1000000 : ℚ) else 0) + (if t=38 then (4213/62500 : ℚ) else 0) + (if t=40 then (-4213/62500 : ℚ) else 0) := by decide +kernel
theorem c24_1 (t : Fin 48) : Cj 1 24 t = (if t=3 then (59509/1000000 : ℝ) else 0) + (if t=13 then (-4213/62500 : ℝ) else 0) + (if t=17 then (-4213/62500 : ℝ) else 0) + (if t=18 then (214281/1000000 : ℝ) else 0) + (if t=24 then (59509/1000000 : ℝ) else 0) + (if t=33 then (-214281/1000000 : ℝ) else 0) + (if t=38 then (4213/62500 : ℝ) else 0) + (if t=40 then (-4213/62500 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_1]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_2 : ∀ t : Fin 48, rCj 2 24 t = (if t=3 then (26619/1000000 : ℚ) else 0) + (if t=13 then (-5047/500000 : ℚ) else 0) + (if t=17 then (-5047/500000 : ℚ) else 0) + (if t=18 then (33713/1000000 : ℚ) else 0) + (if t=24 then (26619/1000000 : ℚ) else 0) + (if t=33 then (-33713/1000000 : ℚ) else 0) + (if t=38 then (5047/500000 : ℚ) else 0) + (if t=40 then (-5047/500000 : ℚ) else 0) := by decide +kernel
theorem c24_2 (t : Fin 48) : Cj 2 24 t = (if t=3 then (26619/1000000 : ℝ) else 0) + (if t=13 then (-5047/500000 : ℝ) else 0) + (if t=17 then (-5047/500000 : ℝ) else 0) + (if t=18 then (33713/1000000 : ℝ) else 0) + (if t=24 then (26619/1000000 : ℝ) else 0) + (if t=33 then (-33713/1000000 : ℝ) else 0) + (if t=38 then (5047/500000 : ℝ) else 0) + (if t=40 then (-5047/500000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_2]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_3 : ∀ t : Fin 48, rCj 3 24 t = (if t=3 then (12507/1000000 : ℚ) else 0) + (if t=13 then (-44533/1000000 : ℚ) else 0) + (if t=17 then (-44533/1000000 : ℚ) else 0) + (if t=18 then (59857/1000000 : ℚ) else 0) + (if t=24 then (12507/1000000 : ℚ) else 0) + (if t=33 then (-59857/1000000 : ℚ) else 0) + (if t=38 then (44533/1000000 : ℚ) else 0) + (if t=40 then (-44533/1000000 : ℚ) else 0) := by decide +kernel
theorem c24_3 (t : Fin 48) : Cj 3 24 t = (if t=3 then (12507/1000000 : ℝ) else 0) + (if t=13 then (-44533/1000000 : ℝ) else 0) + (if t=17 then (-44533/1000000 : ℝ) else 0) + (if t=18 then (59857/1000000 : ℝ) else 0) + (if t=24 then (12507/1000000 : ℝ) else 0) + (if t=33 then (-59857/1000000 : ℝ) else 0) + (if t=38 then (44533/1000000 : ℝ) else 0) + (if t=40 then (-44533/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_3]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_4 : ∀ t : Fin 48, rCj 4 24 t = (if t=3 then (-1167/250000 : ℚ) else 0) + (if t=13 then (16459/1000000 : ℚ) else 0) + (if t=17 then (16459/1000000 : ℚ) else 0) + (if t=18 then (-72843/1000000 : ℚ) else 0) + (if t=24 then (-1167/250000 : ℚ) else 0) + (if t=33 then (72843/1000000 : ℚ) else 0) + (if t=38 then (-16459/1000000 : ℚ) else 0) + (if t=40 then (16459/1000000 : ℚ) else 0) := by decide +kernel
theorem c24_4 (t : Fin 48) : Cj 4 24 t = (if t=3 then (-1167/250000 : ℝ) else 0) + (if t=13 then (16459/1000000 : ℝ) else 0) + (if t=17 then (16459/1000000 : ℝ) else 0) + (if t=18 then (-72843/1000000 : ℝ) else 0) + (if t=24 then (-1167/250000 : ℝ) else 0) + (if t=33 then (72843/1000000 : ℝ) else 0) + (if t=38 then (-16459/1000000 : ℝ) else 0) + (if t=40 then (16459/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_4]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_5 : ∀ t : Fin 48, rCj 5 24 t = (if t=3 then (-3943/1000000 : ℚ) else 0) + (if t=13 then (-5393/1000000 : ℚ) else 0) + (if t=17 then (-5393/1000000 : ℚ) else 0) + (if t=18 then (-2577/100000 : ℚ) else 0) + (if t=24 then (-3943/1000000 : ℚ) else 0) + (if t=33 then (2577/100000 : ℚ) else 0) + (if t=38 then (5393/1000000 : ℚ) else 0) + (if t=40 then (-5393/1000000 : ℚ) else 0) := by decide +kernel
theorem c24_5 (t : Fin 48) : Cj 5 24 t = (if t=3 then (-3943/1000000 : ℝ) else 0) + (if t=13 then (-5393/1000000 : ℝ) else 0) + (if t=17 then (-5393/1000000 : ℝ) else 0) + (if t=18 then (-2577/100000 : ℝ) else 0) + (if t=24 then (-3943/1000000 : ℝ) else 0) + (if t=33 then (2577/100000 : ℝ) else 0) + (if t=38 then (5393/1000000 : ℝ) else 0) + (if t=40 then (-5393/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_5]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_6 : ∀ t : Fin 48, rCj 6 24 t = (if t=3 then (-98/15625 : ℚ) else 0) + (if t=13 then (863/125000 : ℚ) else 0) + (if t=17 then (863/125000 : ℚ) else 0) + (if t=18 then (-48439/1000000 : ℚ) else 0) + (if t=24 then (-98/15625 : ℚ) else 0) + (if t=33 then (48439/1000000 : ℚ) else 0) + (if t=38 then (-863/125000 : ℚ) else 0) + (if t=40 then (863/125000 : ℚ) else 0) := by decide +kernel
theorem c24_6 (t : Fin 48) : Cj 6 24 t = (if t=3 then (-98/15625 : ℝ) else 0) + (if t=13 then (863/125000 : ℝ) else 0) + (if t=17 then (863/125000 : ℝ) else 0) + (if t=18 then (-48439/1000000 : ℝ) else 0) + (if t=24 then (-98/15625 : ℝ) else 0) + (if t=33 then (48439/1000000 : ℝ) else 0) + (if t=38 then (-863/125000 : ℝ) else 0) + (if t=40 then (863/125000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_6]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
theorem rc24_7 : ∀ t : Fin 48, rCj 7 24 t = (if t=3 then (-1241/250000 : ℚ) else 0) + (if t=13 then (-1451/1000000 : ℚ) else 0) + (if t=17 then (-1451/1000000 : ℚ) else 0) + (if t=18 then (-30411/1000000 : ℚ) else 0) + (if t=24 then (-1241/250000 : ℚ) else 0) + (if t=33 then (30411/1000000 : ℚ) else 0) + (if t=38 then (1451/1000000 : ℚ) else 0) + (if t=40 then (-1451/1000000 : ℚ) else 0) := by decide +kernel
theorem c24_7 (t : Fin 48) : Cj 7 24 t = (if t=3 then (-1241/250000 : ℝ) else 0) + (if t=13 then (-1451/1000000 : ℝ) else 0) + (if t=17 then (-1451/1000000 : ℝ) else 0) + (if t=18 then (-30411/1000000 : ℝ) else 0) + (if t=24 then (-1241/250000 : ℝ) else 0) + (if t=33 then (30411/1000000 : ℝ) else 0) + (if t=38 then (1451/1000000 : ℝ) else 0) + (if t=40 then (-1451/1000000 : ℝ) else 0) := by
  rw [← cast_rCj, rc24_7]
  simp only [Rat.cast_add, cast_ite24, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
noncomputable def a24_0 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-25061/1000000 : ℝ) + (e z)^1*(d z)^6*(59509/1000000 : ℝ) + (e z)^2*(d z)^5*(26619/1000000 : ℝ) + (e z)^3*(d z)^4*(12507/1000000 : ℝ) + (e z)^4*(d z)^3*(-1167/250000 : ℝ) + (e z)^5*(d z)^2*(-3943/1000000 : ℝ) + (e z)^6*(d z)^1*(-98/15625 : ℝ) + (e z)^7*(d z)^0*(-1241/250000 : ℝ)
noncomputable def v24_0 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(59509/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(26619/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(12507/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-1167/250000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-3943/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-98/15625 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1241/250000 : ℝ)
noncomputable def a24_1 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(22527/200000 : ℝ) + (e z)^1*(d z)^6*(-4213/62500 : ℝ) + (e z)^2*(d z)^5*(-5047/500000 : ℝ) + (e z)^3*(d z)^4*(-44533/1000000 : ℝ) + (e z)^4*(d z)^3*(16459/1000000 : ℝ) + (e z)^5*(d z)^2*(-5393/1000000 : ℝ) + (e z)^6*(d z)^1*(863/125000 : ℝ) + (e z)^7*(d z)^0*(-1451/1000000 : ℝ)
noncomputable def v24_1 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1451/1000000 : ℝ)
noncomputable def a24_2 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(22527/200000 : ℝ) + (e z)^1*(d z)^6*(-4213/62500 : ℝ) + (e z)^2*(d z)^5*(-5047/500000 : ℝ) + (e z)^3*(d z)^4*(-44533/1000000 : ℝ) + (e z)^4*(d z)^3*(16459/1000000 : ℝ) + (e z)^5*(d z)^2*(-5393/1000000 : ℝ) + (e z)^6*(d z)^1*(863/125000 : ℝ) + (e z)^7*(d z)^0*(-1451/1000000 : ℝ)
noncomputable def v24_2 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1451/1000000 : ℝ)
noncomputable def a24_3 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-27071/250000 : ℝ) + (e z)^1*(d z)^6*(214281/1000000 : ℝ) + (e z)^2*(d z)^5*(33713/1000000 : ℝ) + (e z)^3*(d z)^4*(59857/1000000 : ℝ) + (e z)^4*(d z)^3*(-72843/1000000 : ℝ) + (e z)^5*(d z)^2*(-2577/100000 : ℝ) + (e z)^6*(d z)^1*(-48439/1000000 : ℝ) + (e z)^7*(d z)^0*(-30411/1000000 : ℝ)
noncomputable def v24_3 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(214281/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(33713/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(59857/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-72843/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-2577/100000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-48439/1000000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-30411/1000000 : ℝ)
noncomputable def a24_4 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-25061/1000000 : ℝ) + (e z)^1*(d z)^6*(59509/1000000 : ℝ) + (e z)^2*(d z)^5*(26619/1000000 : ℝ) + (e z)^3*(d z)^4*(12507/1000000 : ℝ) + (e z)^4*(d z)^3*(-1167/250000 : ℝ) + (e z)^5*(d z)^2*(-3943/1000000 : ℝ) + (e z)^6*(d z)^1*(-98/15625 : ℝ) + (e z)^7*(d z)^0*(-1241/250000 : ℝ)
noncomputable def v24_4 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(59509/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(26619/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(12507/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-1167/250000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-3943/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-98/15625 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1241/250000 : ℝ)
noncomputable def a24_5 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(27071/250000 : ℝ) + (e z)^1*(d z)^6*(-214281/1000000 : ℝ) + (e z)^2*(d z)^5*(-33713/1000000 : ℝ) + (e z)^3*(d z)^4*(-59857/1000000 : ℝ) + (e z)^4*(d z)^3*(72843/1000000 : ℝ) + (e z)^5*(d z)^2*(2577/100000 : ℝ) + (e z)^6*(d z)^1*(48439/1000000 : ℝ) + (e z)^7*(d z)^0*(30411/1000000 : ℝ)
noncomputable def v24_5 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-214281/1000000 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-33713/1000000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-59857/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(72843/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(2577/100000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(48439/1000000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(30411/1000000 : ℝ)
noncomputable def a24_6 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(-22527/200000 : ℝ) + (e z)^1*(d z)^6*(4213/62500 : ℝ) + (e z)^2*(d z)^5*(5047/500000 : ℝ) + (e z)^3*(d z)^4*(44533/1000000 : ℝ) + (e z)^4*(d z)^3*(-16459/1000000 : ℝ) + (e z)^5*(d z)^2*(5393/1000000 : ℝ) + (e z)^6*(d z)^1*(-863/125000 : ℝ) + (e z)^7*(d z)^0*(1451/1000000 : ℝ)
noncomputable def v24_6 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(-16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(-863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(1451/1000000 : ℝ)
noncomputable def a24_7 (z : ℝ) : ℝ := (e z)^0*(d z)^7*(22527/200000 : ℝ) + (e z)^1*(d z)^6*(-4213/62500 : ℝ) + (e z)^2*(d z)^5*(-5047/500000 : ℝ) + (e z)^3*(d z)^4*(-44533/1000000 : ℝ) + (e z)^4*(d z)^3*(16459/1000000 : ℝ) + (e z)^5*(d z)^2*(-5393/1000000 : ℝ) + (e z)^6*(d z)^1*(863/125000 : ℝ) + (e z)^7*(d z)^0*(-1451/1000000 : ℝ)
noncomputable def v24_7 (z : ℝ) : ℝ := (2*(1:ℝ)*(e z)^0*(d z)^7)*(-4213/62500 : ℝ) + (2*(2:ℝ)*(e z)^1*(d z)^6)*(-5047/500000 : ℝ) + (2*(3:ℝ)*(e z)^2*(d z)^5)*(-44533/1000000 : ℝ) + (2*(4:ℝ)*(e z)^3*(d z)^4)*(16459/1000000 : ℝ) + (2*(5:ℝ)*(e z)^4*(d z)^3)*(-5393/1000000 : ℝ) + (2*(6:ℝ)*(e z)^5*(d z)^2)*(863/125000 : ℝ) + (2*(7:ℝ)*(e z)^6*(d z)^1)*(-1451/1000000 : ℝ)
theorem arow24_at_0 (z : ℝ) : A48 z 24 0 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_1 (z : ℝ) : A48 z 24 1 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_2 (z : ℝ) : A48 z 24 2 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_3 (z : ℝ) : A48 z 24 3 = a24_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_4 (z : ℝ) : A48 z 24 4 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_5 (z : ℝ) : A48 z 24 5 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_6 (z : ℝ) : A48 z 24 6 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_7 (z : ℝ) : A48 z 24 7 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_8 (z : ℝ) : A48 z 24 8 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_9 (z : ℝ) : A48 z 24 9 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_10 (z : ℝ) : A48 z 24 10 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_11 (z : ℝ) : A48 z 24 11 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_12 (z : ℝ) : A48 z 24 12 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_13 (z : ℝ) : A48 z 24 13 = a24_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_14 (z : ℝ) : A48 z 24 14 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_15 (z : ℝ) : A48 z 24 15 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_16 (z : ℝ) : A48 z 24 16 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_17 (z : ℝ) : A48 z 24 17 = a24_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_18 (z : ℝ) : A48 z 24 18 = a24_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_19 (z : ℝ) : A48 z 24 19 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_20 (z : ℝ) : A48 z 24 20 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_21 (z : ℝ) : A48 z 24 21 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_22 (z : ℝ) : A48 z 24 22 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_23 (z : ℝ) : A48 z 24 23 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_24 (z : ℝ) : A48 z 24 24 = a24_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_25 (z : ℝ) : A48 z 24 25 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_26 (z : ℝ) : A48 z 24 26 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_27 (z : ℝ) : A48 z 24 27 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_28 (z : ℝ) : A48 z 24 28 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_29 (z : ℝ) : A48 z 24 29 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_30 (z : ℝ) : A48 z 24 30 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_31 (z : ℝ) : A48 z 24 31 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_32 (z : ℝ) : A48 z 24 32 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_33 (z : ℝ) : A48 z 24 33 = a24_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_34 (z : ℝ) : A48 z 24 34 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_35 (z : ℝ) : A48 z 24 35 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_36 (z : ℝ) : A48 z 24 36 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_37 (z : ℝ) : A48 z 24 37 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_38 (z : ℝ) : A48 z 24 38 = a24_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_39 (z : ℝ) : A48 z 24 39 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_40 (z : ℝ) : A48 z 24 40 = a24_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_41 (z : ℝ) : A48 z 24 41 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_42 (z : ℝ) : A48 z 24 42 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_43 (z : ℝ) : A48 z 24 43 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_44 (z : ℝ) : A48 z 24 44 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_45 (z : ℝ) : A48 z 24 45 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_46 (z : ℝ) : A48 z 24 46 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24_at_47 (z : ℝ) : A48 z 24 47 = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [a24_0, a24_1, a24_2, a24_3, a24_4, a24_5, a24_6, a24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem arow24 (z : ℝ) (t : Fin 48) : A48 z 24 t = (if t=3 then a24_0 z else 0) + (if t=13 then a24_1 z else 0) + (if t=17 then a24_2 z else 0) + (if t=18 then a24_3 z else 0) + (if t=24 then a24_4 z else 0) + (if t=33 then a24_5 z else 0) + (if t=38 then a24_6 z else 0) + (if t=40 then a24_7 z else 0) := by
  fin_cases t
  · change A48 z 24 0 = _
    rw [arow24_at_0]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 1 = _
    rw [arow24_at_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 2 = _
    rw [arow24_at_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 3 = _
    rw [arow24_at_3]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 4 = _
    rw [arow24_at_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 5 = _
    rw [arow24_at_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 6 = _
    rw [arow24_at_6]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 7 = _
    rw [arow24_at_7]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 8 = _
    rw [arow24_at_8]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 9 = _
    rw [arow24_at_9]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 10 = _
    rw [arow24_at_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 11 = _
    rw [arow24_at_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 12 = _
    rw [arow24_at_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 13 = _
    rw [arow24_at_13]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 14 = _
    rw [arow24_at_14]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 15 = _
    rw [arow24_at_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 16 = _
    rw [arow24_at_16]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 17 = _
    rw [arow24_at_17]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 18 = _
    rw [arow24_at_18]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 19 = _
    rw [arow24_at_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 20 = _
    rw [arow24_at_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 21 = _
    rw [arow24_at_21]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 22 = _
    rw [arow24_at_22]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 23 = _
    rw [arow24_at_23]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 24 = _
    rw [arow24_at_24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 25 = _
    rw [arow24_at_25]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 26 = _
    rw [arow24_at_26]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 27 = _
    rw [arow24_at_27]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 28 = _
    rw [arow24_at_28]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 29 = _
    rw [arow24_at_29]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 30 = _
    rw [arow24_at_30]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 31 = _
    rw [arow24_at_31]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 32 = _
    rw [arow24_at_32]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 33 = _
    rw [arow24_at_33]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 34 = _
    rw [arow24_at_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 35 = _
    rw [arow24_at_35]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 36 = _
    rw [arow24_at_36]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 37 = _
    rw [arow24_at_37]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 38 = _
    rw [arow24_at_38]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 39 = _
    rw [arow24_at_39]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 40 = _
    rw [arow24_at_40]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 41 = _
    rw [arow24_at_41]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 42 = _
    rw [arow24_at_42]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 43 = _
    rw [arow24_at_43]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 44 = _
    rw [arow24_at_44]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 45 = _
    rw [arow24_at_45]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 46 = _
    rw [arow24_at_46]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change A48 z 24 47 = _
    rw [arow24_at_47]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem vrow24_at_0 (z : ℝ) : B48 z 24 0 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_1 (z : ℝ) : B48 z 24 1 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_2 (z : ℝ) : B48 z 24 2 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_3 (z : ℝ) : B48 z 24 3 = v24_0 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_4 (z : ℝ) : B48 z 24 4 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_5 (z : ℝ) : B48 z 24 5 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_6 (z : ℝ) : B48 z 24 6 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_7 (z : ℝ) : B48 z 24 7 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_8 (z : ℝ) : B48 z 24 8 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_9 (z : ℝ) : B48 z 24 9 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_10 (z : ℝ) : B48 z 24 10 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_11 (z : ℝ) : B48 z 24 11 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_12 (z : ℝ) : B48 z 24 12 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_13 (z : ℝ) : B48 z 24 13 = v24_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_14 (z : ℝ) : B48 z 24 14 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_15 (z : ℝ) : B48 z 24 15 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_16 (z : ℝ) : B48 z 24 16 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_17 (z : ℝ) : B48 z 24 17 = v24_2 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_18 (z : ℝ) : B48 z 24 18 = v24_3 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_19 (z : ℝ) : B48 z 24 19 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_20 (z : ℝ) : B48 z 24 20 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_21 (z : ℝ) : B48 z 24 21 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_22 (z : ℝ) : B48 z 24 22 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_23 (z : ℝ) : B48 z 24 23 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_24 (z : ℝ) : B48 z 24 24 = v24_4 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_25 (z : ℝ) : B48 z 24 25 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_26 (z : ℝ) : B48 z 24 26 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_27 (z : ℝ) : B48 z 24 27 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_28 (z : ℝ) : B48 z 24 28 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_29 (z : ℝ) : B48 z 24 29 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_30 (z : ℝ) : B48 z 24 30 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_31 (z : ℝ) : B48 z 24 31 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_32 (z : ℝ) : B48 z 24 32 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_33 (z : ℝ) : B48 z 24 33 = v24_5 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_34 (z : ℝ) : B48 z 24 34 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_35 (z : ℝ) : B48 z 24 35 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_36 (z : ℝ) : B48 z 24 36 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_37 (z : ℝ) : B48 z 24 37 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_38 (z : ℝ) : B48 z 24 38 = v24_6 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_39 (z : ℝ) : B48 z 24 39 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_40 (z : ℝ) : B48 z 24 40 = v24_7 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_41 (z : ℝ) : B48 z 24 41 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_42 (z : ℝ) : B48 z 24 42 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_43 (z : ℝ) : B48 z 24 43 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_44 (z : ℝ) : B48 z 24 44 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_45 (z : ℝ) : B48 z 24 45 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_46 (z : ℝ) : B48 z 24 46 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24_at_47 (z : ℝ) : B48 z 24 47 = 0 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, c24_0, c24_1, c24_2, c24_3, c24_4, c24_5, c24_6, c24_7]
  norm_num [v24_0, v24_1, v24_2, v24_3, v24_4, v24_5, v24_6, v24_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem vrow24 (z : ℝ) (t : Fin 48) : B48 z 24 t = (if t=3 then v24_0 z else 0) + (if t=13 then v24_1 z else 0) + (if t=17 then v24_2 z else 0) + (if t=18 then v24_3 z else 0) + (if t=24 then v24_4 z else 0) + (if t=33 then v24_5 z else 0) + (if t=38 then v24_6 z else 0) + (if t=40 then v24_7 z else 0) := by
  fin_cases t
  · change B48 z 24 0 = _
    rw [vrow24_at_0]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 1 = _
    rw [vrow24_at_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 2 = _
    rw [vrow24_at_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 3 = _
    rw [vrow24_at_3]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 4 = _
    rw [vrow24_at_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 5 = _
    rw [vrow24_at_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 6 = _
    rw [vrow24_at_6]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 7 = _
    rw [vrow24_at_7]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 8 = _
    rw [vrow24_at_8]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 9 = _
    rw [vrow24_at_9]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 10 = _
    rw [vrow24_at_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 11 = _
    rw [vrow24_at_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 12 = _
    rw [vrow24_at_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 13 = _
    rw [vrow24_at_13]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 14 = _
    rw [vrow24_at_14]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 15 = _
    rw [vrow24_at_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 16 = _
    rw [vrow24_at_16]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 17 = _
    rw [vrow24_at_17]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 18 = _
    rw [vrow24_at_18]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 19 = _
    rw [vrow24_at_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 20 = _
    rw [vrow24_at_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 21 = _
    rw [vrow24_at_21]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 22 = _
    rw [vrow24_at_22]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 23 = _
    rw [vrow24_at_23]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 24 = _
    rw [vrow24_at_24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 25 = _
    rw [vrow24_at_25]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 26 = _
    rw [vrow24_at_26]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 27 = _
    rw [vrow24_at_27]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 28 = _
    rw [vrow24_at_28]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 29 = _
    rw [vrow24_at_29]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 30 = _
    rw [vrow24_at_30]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 31 = _
    rw [vrow24_at_31]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 32 = _
    rw [vrow24_at_32]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 33 = _
    rw [vrow24_at_33]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 34 = _
    rw [vrow24_at_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 35 = _
    rw [vrow24_at_35]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 36 = _
    rw [vrow24_at_36]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 37 = _
    rw [vrow24_at_37]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 38 = _
    rw [vrow24_at_38]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 39 = _
    rw [vrow24_at_39]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 40 = _
    rw [vrow24_at_40]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 41 = _
    rw [vrow24_at_41]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 42 = _
    rw [vrow24_at_42]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 43 = _
    rw [vrow24_at_43]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 44 = _
    rw [vrow24_at_44]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 45 = _
    rw [vrow24_at_45]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 46 = _
    rw [vrow24_at_46]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change B48 z 24 47 = _
    rw [vrow24_at_47]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
end S57R656
