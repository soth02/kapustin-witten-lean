import GmLiteralFiniteMatrix202
import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmActualOrderedBlock207
noncomputable def profile (a : ℕ) (y s : ℝ) (β : Bool) : Fin 4 → ℝ → ℝ :=
  ![fun v => if β then Vp a (v*y)*Rm a (v*s)-Rp a (v*y)*Rm a (v*s)*qa a v
      else Rp a (v*y)*Vm a (v*s)-Rp a (v*y)*Rm a (v*s)*qa a v,
    fun v => if β then -(Vp a (v*y)*Rp a (v*s))+Rp a (v*y)*Rp a (v*s)*qa a v
      else -(Rp a (v*y)*Vp a (v*s))+Rp a (v*y)*Rp a (v*s)*qa a v,
    fun v => if β then Vm a (v*y)*Rm a (v*s)-Rm a (v*y)*Rm a (v*s)*qa a v
      else Rm a (v*y)*Vm a (v*s)-Rm a (v*y)*Rm a (v*s)*qa a v,
    fun v => if β then -(Vm a (v*y)*Rp a (v*s))+Rm a (v*y)*Rp a (v*s)*qa a v
      else -(Rm a (v*y)*Vp a (v*s))+Rm a (v*y)*Rp a (v*s)*qa a v]
noncomputable def tableF (a : ℕ) (β : Bool) : Fin 4 → ℝ → ℝ :=
  if β then ![Rm a, Rp a, Rm a, Rp a] else ![Rp a, Rp a, Rm a, Rm a]
noncomputable def tableG (a : ℕ) (β : Bool) : Fin 4 → ℝ → ℝ :=
  if β then ![Vp a, Vp a, Vm a, Vm a] else ![Vm a, Vp a, Vm a, Vp a]
noncomputable def tableR (a : ℕ) (β : Bool) : Fin 4 → ℝ → ℝ :=
  if β then ![Rp a, Rp a, Rm a, Rm a] else ![Rm a, Rp a, Rm a, Rp a]
noncomputable def tableSign : Fin 4 → ℝ := ![1,-1,1,-1]

theorem tableF_mem (a : ℕ) (β : Bool) (i : Fin 4) :
    tableF a β i = Rp a ∨ tableF a β i = Rm a := by
  cases β <;> fin_cases i <;> simp [tableF]
theorem tableG_mem (a : ℕ) (β : Bool) (i : Fin 4) :
    tableG a β i = Vp a ∨ tableG a β i = Vm a := by
  cases β <;> fin_cases i <;> simp [tableG]
theorem tableR_mem (a : ℕ) (β : Bool) (i : Fin 4) :
    tableR a β i = Rp a ∨ tableR a β i = Rm a := by
  cases β <;> fin_cases i <;> simp [tableR]
theorem tableSign_mem (i : Fin 4) : tableSign i = 1 ∨ tableSign i = -1 := by
  fin_cases i <;> simp [tableSign]
theorem profile_global (a : ℕ) (y s : ℝ) (β : Bool) (i : Fin 4) :
    profile a y s β i = fun v => tableSign i * (if β then
      tableG a β i (v*y)*tableF a β i (v*s) -
        tableR a β i (v*y)*tableF a β i (v*s)*qa a v
      else tableF a β i (v*y)*tableG a β i (v*s) -
        tableF a β i (v*y)*tableR a β i (v*s)*qa a v) := by
  funext v
  cases β <;> fin_cases i <;> simp [profile, tableSign, tableF, tableG, tableR] <;> ring
end GmActualOrderedBlock207
