import Input3SlopeCompletion
import Input3SlopeFourierRows

open KWTargetPerturbation Input3PhysicalKernel Input3Shell MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

/-- The literal angular-sector remainder after the exponential modes have all been summed. -/
def HorizontalSector (B : ℝ) : Prop := ∀ (i : Fin 5) (j : Fin 3) (p q : Point), Guard p q →
    2*|p 3-q 3| ≤ rT p q → rT p q ≤ p 3/16 → p 3≠q 3 →
      ‖freqOp i j p q‖ ≤ B*(p 3)*((rT p q)⁻¹)^5

theorem vertical_part :
    ∃ G : ℝ, 0≤G ∧ ∀ (i : Fin 5) (p q : Point), Guard p q → rT p q ≤ 2*|p 3-q 3| →
    rT p q ≤ p 3/16 → ∀ j : Fin 4,
    DifferentiableAt ℝ (fun t : ℝ => physical i (Function.update p j t) q) (p j) ∧
    ‖deriv (fun t : ℝ => physical i (Function.update p j t) q) (p j)‖ ≤
      G*slopeWeight i (p 3) (rT p q) := by
  obtain ⟨S,hS,hs⟩ := actual_size
  obtain ⟨B,hB,h⟩ := vertical_freq_bound
  refine ⟨multiplierConstant S B,by dsimp [multiplierConstant];positivity,?_⟩
  intro i p q hg hsector hr j
  have hpos : 0<rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  have hne : p 3≠q 3 := by
    intro e
    rw [e,sub_self,abs_zero,mul_zero] at hsector
    linarith
  exact coord_bound hS.le hB.le hs hg hr hne (fun a b => physical_horizontal a b hg.1 hg.2.1 hne) (fun a b => h a b p q hg hsector (by linarith [hg.1.1])) i j

theorem near_of_horizontal {B : ℝ} (hB : 0≤B) (h : HorizontalSector B)
    {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ A, NearEstimates ζ A := by
  obtain ⟨S,hS,hs⟩ := actual_size
  obtain ⟨D,hD,hv⟩ := vertical_freq_bound
  let C := max B D
  have hC : 0≤C := hB.trans (le_max_left ..)
  have hG : 0≤multiplierConstant S C := by dsimp [multiplierConstant];positivity
  apply near_estimates hS.le hG hs _ hζ
  intro i p q hg hr hne j
  apply coord_bound hS.le hC hs hg hr hne (fun a b => physical_horizontal a b hg.1 hg.2.1 hne) _ i j
  intro a b
  have hy := hg.1.1
  have hp : 0≤rT p q := Real.sqrt_nonneg _
  rcases le_total (rT p q) (2*|p 3-q 3|) with H|H
  · exact (hv a b p q hg H (by linarith)).trans (by dsimp [C];gcongr;exact le_max_right ..)
  · exact (h a b p q hg H hr hne).trans (by dsimp [C];gcongr;exact le_max_left ..)

end Input3NearSlope
