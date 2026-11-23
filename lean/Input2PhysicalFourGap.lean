import Input2FourFrame
import Input2PhysicalFourRows
import Input2AngularExteriorIntegrated
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314 MeasureTheory
open scoped ContDiff
namespace Input2ConeComparison

def fourAction (k : ℤ) (ψ : ℝ → Four) (b : ℝ) : Four :=
  fourPrincipal (rho b) (deriv ψ b) + fourPotential k b (rho b) (Real.sqrt 2) (ψ b)

theorem physical_four_jet {ψ : ℝ → Four} {b : ℝ} (hψ : DifferentiableAt ℝ ψ b)
    (m : ℤ) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    meridian generator m (fourEmbed ∘ ψ) b = fourEmbed (fourAction (-m) ψ b) := by
  rw [meridian,four_deriv hψ]
  change (-rho b) • principal 0 (principal 2 (fourEmbed _)) +
    Input2CoeffExist569.coeffFormula generator m b (fourEmbed (ψ b)) = _
  have hv := coefficient_four (-m) b hb (ψ b)
  rw [neg_neg] at hv
  rw [four_derivative,hv,fourAction,← fourCLM_apply, ← fourCLM_apply, ← map_add,fourCLM_apply]

def FourGap (k : ℤ) : Prop :=
  ∀ (ψ : ℝ → Four), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
    (9/16 : ℝ)*(∫ b in Set.Ioo (0:ℝ) 1, ‖ψ b‖^2) ≤
      ∫ b in Set.Ioo (0:ℝ) 1, ‖fourAction k ψ b‖^2

theorem four_matrix_principal (b : ℝ) (y : Four) :
    (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4,
      (((!![0, 0, -Real.sqrt (1 - b ^ 2), 0;
          0, 0, 0, -Real.sqrt (1 - b ^ 2);
          Real.sqrt (1 - b ^ 2), 0, 0, 0;
          0, Real.sqrt (1 - b ^ 2), 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * y j) = fourPrincipal (rho b) y := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four,fourPrincipal,rho]

theorem four_matrix_potential (k b : ℝ) (x : Four) :
    (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4,
      (((!![-k-1, Real.sqrt 2*Real.sqrt (1 - b ^ 2), (k-1)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b;
          Real.sqrt 2*Real.sqrt (1 - b ^ 2), -k, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k*b/Real.sqrt (1 - b ^ 2);
          (k-2)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k, -Real.sqrt 2*Real.sqrt (1 - b ^ 2);
          Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, (k-1)*b/Real.sqrt (1 - b ^ 2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2), k-1] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * x j) =
      fourPotential k b (rho b) (Real.sqrt 2) x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four,fourPotential,rho] <;> ring

theorem four_exterior_gap (k : ℤ) (hk : k ≤ -1 ∨ 2 ≤ k) : FourGap k := by
  have hkr : (k:ℝ) ≤ -1 ∨ 2 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨A,V,hA,hV,hgap⟩ := Input2AngularExteriorIntegrated.exterior_integrated k hkr
  intro ψ hψ hs
  have h := hgap ψ hψ hs
  simp only [hA,hV,four_matrix_principal,four_matrix_potential,Complex.ofReal_intCast] at h
  exact h

theorem physical_four_gap (m : ℤ) (hg : FourGap (-m)) (ψ : ℝ → Four)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Set.Ioo 0 1) :
    (9/16:ℝ)*(∫ b in Set.Ioo (0:ℝ) 1, ‖fourEmbed (ψ b)‖^2) ≤
      ∫ b in Set.Ioo (0:ℝ) 1, ‖meridian generator m (fourEmbed ∘ ψ) b‖^2 := by
  have h := hg ψ hψ hs
  have eq : (∫ b in Set.Ioo (0:ℝ) 1, ‖meridian generator m (fourEmbed ∘ ψ) b‖^2) =
      ∫ b in Set.Ioo (0:ℝ) 1, 4*‖fourAction (-m) ψ b‖^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro b hb
    dsimp only
    rw [physical_four_jet (hψ.differentiable (by simp) b) m hb,four_norm]
  simp only [eq,four_norm,integral_const_mul]
  linarith
end Input2ConeComparison
#print axioms Input2ConeComparison.physical_four_jet
#print axioms Input2ConeComparison.four_exterior_gap
