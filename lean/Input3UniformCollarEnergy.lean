import Input3UniformCollarSquares
import Input3LocalCubeEnergy
open Input3SeparatedKernel GmAffineEntrySumNorm1301 MeasureTheory
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarEnergy

theorem cube_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y<4 → 0<s → s<4 →
      (2*s≤y ∨ 2*y≤s) → ∀ k l : Fin 24,
      (∫ r in CubeOrthogonality1160.Q 3, ‖kernel i y s r k l‖^2) ≤
      C*(min y s/max y s)^2*((max y s)⁻¹)^3 := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarSquares.square_sum
  refine ⟨(1/216)*C,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hor k l
  have hne : y≠s := by rcases hor with h|h <;> linarith
  rw [Input3LocalFourierL2.cube_energy i hy hy4 hs hs4 hne]
  have h := (H i y s hy hy4.le hs hs4.le hor _ (fun n =>
    ⟨norm_nonneg _,Input3UniformModes.entry_le (coeff i y s n) k l⟩)).2
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/216)).trans_eq ?_
  ring

end Input3UniformCollarEnergy
