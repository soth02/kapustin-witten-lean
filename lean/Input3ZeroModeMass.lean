import Input3ZeroValueMass

open GmOffDiagSym159 Input3SeparatedKernel MeasureTheory MWLitSpectralMassBounds155 Input3ModeJump
open scoped Interval Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalMass

theorem mass_contact (y : ℝ) : 1 + Ac * massRow Ec 0 y = massRow Ec 4 y := by
  have e (r : ℝ) (A : M24) : (r : ℂ) • A = r • A := (RCLike.real_smul_eq_coe_smul (K:=ℂ) r A).symm
  have h₁ : Ac * Ec 1 = (1:ℝ) • Ec 1 := by simpa using (Input3Clifford.A_eigen 1 (Or.inl rfl)).1
  have h₂ : Ac * Ec 2 = (2:ℝ) • Ec 2 := by simpa [← e] using (Input3Clifford.A_eigen 2 (Or.inr rfl)).1
  have h₃ : Ac * Ec (-1) = (-1:ℝ) • Ec (-1) := by simpa [← e] using (Input3Clifford.A_eigen 1 (Or.inl rfl)).2
  have h₄ : Ac * Ec (-2) = (-2:ℝ) • Ec (-2) := by simpa [← e] using (Input3Clifford.A_eigen 2 (Or.inr rfl)).2
  rw [← Ec_sum,massRow_zero,massRow_four]
  simp only [comb,mul_add,mul_smul_comm,h₁,h₂,h₃,h₄,smul_smul]
  module

def Aleft : M24 →L[ℝ] M24 :=
  LinearMap.toContinuousLinearMap (⟨⟨fun X => Ac * X, fun _ _ => mul_add ..⟩,
    fun _ _ => mul_smul_comm ..⟩ : M24 →ₗ[ℝ] M24)

theorem normal_density (y s : ℝ) :
    s⁻¹ • coeff 4 y s 0 = Aleft (density y s) := by
  change s⁻¹ • mult 4 _ 0 y = Ac * (s⁻¹ • mult 0 _ 0 y)
  simp [mult,GmZeroMode212.Hn_zero,mul_smul_comm]

/-- For the four derivative rows the last row contains the local identity from
the normal jump. This is the contact term in 920's mass formula. -/
theorem all_mass (i : Fin 5) {y : ℝ} (hy : 0 < y) (hy4 : y < 4) :
    IntervalIntegrable (fun s => s⁻¹ • coeff i y s 0) volume 0 4 ∧
    (if i = 4 then (1:M24) else 0) + (∫ s in (0:ℝ)..4, s⁻¹ • coeff i y s 0) = massRow Ec i y := by
  obtain ⟨hv,ev⟩ := value_mass hy hy4
  have tangent (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3) : (fun s : ℝ => s⁻¹ • coeff i y s 0) = (fun _ => (0:M24)) := by
    rcases hi with h|h|h <;> subst i <;> funext s <;> simp [coeff,mult,xi]
  by_cases hz : i = 0
  · subst i; exact ⟨hv,by simpa [density] using ev⟩
  by_cases hn : i = 4
  · subst i
    simp_rw [normal_density]
    refine ⟨⟨Aleft.integrable_comp hv.1,Aleft.integrable_comp hv.2⟩,?_⟩
    rw [Aleft.intervalIntegral_comp_comm hv,ev]
    exact mass_contact y
  · have ht : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rw [tangent i ht]
    simp [massRow,hz,hn]

end Input3PhysicalMass
