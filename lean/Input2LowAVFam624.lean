import Input2B4ShiftGen601
import Input2B4ShiftEntries601
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false
open scoped BigOperators
namespace Input2LowAVFam624

theorem low_fam_AV (k : ℝ) :
    ∃ A V : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4),
      (∀ (b : ℝ) (y : EuclideanSpace ℂ (Fin 4)), A b y = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, (((!![0, 0, -Real.sqrt (1 - b ^ 2), 0;
          0, 0, 0, -Real.sqrt (1 - b ^ 2);
          Real.sqrt (1 - b ^ 2), 0, 0, 0;
          0, Real.sqrt (1 - b ^ 2), 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * y j)) ∧
      (∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)), V b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, (((!![-k-1, Real.sqrt 2*Real.sqrt (1 - b ^ 2), (k-1)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b;
          Real.sqrt 2*Real.sqrt (1 - b ^ 2), -k, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k*b/Real.sqrt (1 - b ^ 2);
          (k-2)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k, -Real.sqrt 2*Real.sqrt (1 - b ^ 2);
          Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, (k-1)*b/Real.sqrt (1 - b ^ 2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2), k-1] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * x j)) ∧
      ContinuousOn A (Set.Ioo 0 1) ∧ ContinuousOn V (Set.Ioo 0 1) := by
  let aa := fun (i j : Fin 4) (b : ℝ) => (!![0, 0, -Real.sqrt (1 - b ^ 2), 0;
          0, 0, 0, -Real.sqrt (1 - b ^ 2);
          Real.sqrt (1 - b ^ 2), 0, 0, 0;
          0, Real.sqrt (1 - b ^ 2), 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j
  let vv := fun (i j : Fin 4) (b : ℝ) => (!![-k-1, Real.sqrt 2*Real.sqrt (1 - b ^ 2), (k-1)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b;
          Real.sqrt 2*Real.sqrt (1 - b ^ 2), -k, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k*b/Real.sqrt (1 - b ^ 2);
          (k-2)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k, -Real.sqrt 2*Real.sqrt (1 - b ^ 2);
          Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, (k-1)*b/Real.sqrt (1 - b ^ 2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2), k-1] : Matrix (Fin 4) (Fin 4) ℝ) i j
  obtain ⟨A,hA⟩ := Input2B4ShiftGen601.exists_family aa
  obtain ⟨V,hV⟩ := Input2B4ShiftGen601.exists_family vv
  refine ⟨A,V,hA,hV,Input2B4ShiftGen601.family_continuousOn _ _ hA _ ?_,
    Input2B4ShiftGen601.family_continuousOn _ _ hV _ ?_⟩
  · intro i j x hx
    have hx0 := ne_of_gt hx.1
    have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos x hx)
    apply ContinuousAt.continuousWithinAt
    fin_cases i <;> fin_cases j
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (-Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (-Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (0 : ℝ)) x
      fun_prop (disch := positivity)
  · intro i j x hx
    have hx0 := ne_of_gt hx.1
    have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos x hx)
    apply ContinuousAt.continuousWithinAt
    fin_cases i <;> fin_cases j
    · change ContinuousAt (fun b : ℝ => (-k-1 : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt 2*Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => ((k-1)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt 2*Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (-k : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (k*b/Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => ((k-2)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (k : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (-Real.sqrt 2*Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => ((k-1)*b/Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (-Real.sqrt 2*Real.sqrt (1 - b ^ 2) : ℝ)) x
      fun_prop (disch := positivity)
    · change ContinuousAt (fun b : ℝ => (k-1 : ℝ)) x
      fun_prop (disch := positivity)

theorem low_V_rows (k : ℤ) (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)) :
    (WithLp.equiv 2 (Fin 4 → ℂ)).symm
      (fun i => ∑ j : Fin 4, (((!![-(k : ℝ)-1, Real.sqrt 2*Real.sqrt (1 - b ^ 2), ((k : ℝ)-1)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b;
        Real.sqrt 2*Real.sqrt (1 - b ^ 2), -(k : ℝ), Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, (k : ℝ)*b/Real.sqrt (1 - b ^ 2);
        ((k : ℝ)-2)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, (k : ℝ), -Real.sqrt 2*Real.sqrt (1 - b ^ 2);
        Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, ((k : ℝ)-1)*b/Real.sqrt (1 - b ^ 2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2), (k : ℝ)-1] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * x j) =
    (WithLp.equiv 2 (Fin 4 → ℂ)).symm
      ![-((((k : ℝ) + 1 : ℝ) : ℂ) * x 0 +
            ((-(Real.sqrt 2 * Real.sqrt (1 - b ^ 2)) : ℝ) : ℂ) * x 1) +
          ((((k : ℝ) - 2) * b / Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - b ^ 2) / b +
            b / Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * x 2 +
          ((Real.sqrt 2 * Real.sqrt (1 - b ^ 2) ^ 2 / b : ℝ) : ℂ) * x 3,
        -(((-(Real.sqrt 2 * Real.sqrt (1 - b ^ 2)) : ℝ) : ℂ) * x 0 +
            (((k : ℝ) : ℝ) : ℂ) * x 1) +
          ((Real.sqrt 2 * Real.sqrt (1 - b ^ 2) ^ 2 / b : ℝ) : ℂ) * x 2 +
          ((((k : ℝ) - 1) * b / Real.sqrt (1 - b ^ 2) + b / Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * x 3,
        ((((k : ℝ) - 2) * b / Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - b ^ 2) / b : ℝ) : ℂ) * x 0 +
          ((Real.sqrt 2 * Real.sqrt (1 - b ^ 2) ^ 2 / b : ℝ) : ℂ) * x 1 +
          (((k : ℝ) : ℝ) : ℂ) * x 2 +
          ((-(Real.sqrt 2 * Real.sqrt (1 - b ^ 2)) : ℝ) : ℂ) * x 3,
        ((Real.sqrt 2 * Real.sqrt (1 - b ^ 2) ^ 2 / b : ℝ) : ℂ) * x 0 +
          ((((k : ℝ) - 1) * b / Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * x 1 +
          ((-(Real.sqrt 2 * Real.sqrt (1 - b ^ 2)) : ℝ) : ℂ) * x 2 +
          ((((k : ℝ) - 1 : ℝ) : ℂ)) * x 3] := by
  apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
  funext i
  fin_cases i <;> simp [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

end Input2LowAVFam624
