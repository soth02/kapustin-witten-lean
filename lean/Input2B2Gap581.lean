import Input2B2Shifted581
import YoungShift
import Input2B2Calculus575
import Input2FormCertificate555
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2B2Gap581

theorem b2_gap (k : ℤ)
    (hpot : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      (13 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 +
          (((k : ℝ) + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 -
          ((k : ℝ) + 1 - 1 / b ^ 2) ∧
      (13 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 +
          (((k : ℝ) + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 +
          ((k : ℝ) + 2 - 1 / b ^ 2))
    (A V : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
    (hA : ∀ (b : ℝ) (y : EuclideanSpace ℂ (Fin 2)), A b y =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![-(((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * y 1), ((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * y 0])
    (hV : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 2)), V b x =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![((-(k : ℝ) - 1 : ℝ) : ℂ) * x 0 +
            (((((k : ℝ) + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) : ℝ) : ℂ) * x 1,
          (((((k : ℝ) + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) : ℝ) : ℂ) * x 0 +
            (((k : ℝ) : ℝ) : ℂ) * x 1])
    (ψ : ℝ → EuclideanSpace ℂ (Fin 2)) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Set.Ioo 0 1) :
    (∫ b in Set.Ioo (0 : ℝ) 1, ‖ψ b‖ ^ 2) ≤
      ∫ b in Set.Ioo (0 : ℝ) 1, ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2 := by
  let VH := fun b => V b + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2))
  have hVH : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 2)), VH b x =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![((-((k : ℝ) + 1 / 2) : ℝ) : ℂ) * x 0 +
            (((((k : ℝ) + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) : ℝ) : ℂ) * x 1,
          (((((k : ℝ) + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) : ℝ) : ℂ) * x 0 +
            ((((k : ℝ) + 1 / 2) : ℝ) : ℂ) * x 1] := by
    intro b x
    ext i
    fin_cases i <;> simp [VH, hV, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div] <;> ring
  have hshift := Input2B2Shifted581.b2_shifted_gap k hpot A VH hA hVH ψ hψ hψs
  obtain ⟨_, hr, hw, hz, _, _, _⟩ := Input2B2Calculus575.b2_scalar_calculus k
  have hAe : A = fun b => Input2B2Shifted581.mat 0
      (-(Real.sqrt (1-b^2))) (Real.sqrt (1-b^2)) 0 := by
    funext b; apply ContinuousLinearMap.ext; intro y
    ext i; fin_cases i <;> simp [hA]
  have hVe : V = fun b => Input2B2Shifted581.mat (-(k:ℝ)-1)
      (((k:ℝ)+3)*b/Real.sqrt (1-b^2)+Real.sqrt (1-b^2)/b)
      (((k:ℝ)+2)*b/Real.sqrt (1-b^2)+Real.sqrt (1-b^2)/b) (k:ℝ) := by
    funext b; apply ContinuousLinearMap.ext; intro x
    ext i; fin_cases i <;> simp [hV]
  have hAc : ContinuousOn A (Set.Ioo 0 1) := by
    rw [hAe]
    exact Input2B2Shifted581.mat_cont continuousOn_const hr.neg hr continuousOn_const
  have hVc : ContinuousOn V (Set.Ioo 0 1) := by
    rw [hVe]
    exact Input2B2Shifted581.mat_cont continuousOn_const hz hw continuousOn_const
  have hVHc : ContinuousOn VH (Set.Ioo 0 1) := hVc.add continuousOn_const
  let F := fun b => A b (deriv ψ b) + VH b (ψ b)
  have hFc : ContinuousOn F (Set.Ioo 0 1) :=
    (hAc.clm_apply (hψ.continuous_deriv (by norm_num)).continuousOn).add
      (hVHc.clm_apply hψ.continuous.continuousOn)
  have hψ0 : ∀ b, b ∉ tsupport ψ → ψ b = 0 := fun b hb =>
    image_eq_zero_of_nmem_tsupport hb
  have hd0 : ∀ b, b ∉ tsupport ψ → deriv ψ b = 0 := by
    intro b hb
    by_contra hn
    exact hb (support_deriv_subset hn)
  have hF0 : ∀ b, b ∉ tsupport ψ → F b = 0 := by
    intro b hb
    simp [F, hψ0 b hb, hd0 b hb]
  have hFi := Input2FormCertificate555.integrable_of_continuousOn_of_eq_zero ψ hψs
    (fun b => ‖F b‖^2) (hFc.norm.pow 2) (by intro b hb; simp [hF0 b hb])
  have hψi := Input2FormCertificate555.integrable_of_continuousOn_of_eq_zero ψ hψs
    (fun b => ‖ψ b‖^2) (hψ.continuous.continuousOn.norm.pow 2)
    (by intro b hb; simp [hψ0 b hb])
  have hFψi := Input2FormCertificate555.integrable_of_continuousOn_of_eq_zero ψ hψs
    (fun b => ‖F b - (1/2:ℝ) • ψ b‖^2)
    ((hFc.sub (continuousOn_const.smul hψ.continuous.continuousOn)).norm.pow 2)
    (by intro b hb; simp [hF0 b hb, hψ0 b hb])
  have heq : ∀ b, F b - (1/2:ℝ) • ψ b = A b (deriv ψ b) + V b (ψ b) := by
    intro b
    simp [F, VH, ← add_assoc]
  simpa only [heq] using Input2YoungShift575.young_shift F ψ hFi hψi hFψi hshift

end Input2B2Gap581
