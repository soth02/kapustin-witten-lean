import Repair529
import First527
set_option autoImplicit false
namespace KWGT231Repair531
open KWGT231BarB KWGT231Repair529

theorem d2_add {R : ℝ} {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (i : Fin 3)
    (hf : ContDiffOn ℝ 2 f (HalfBall R)) (hg : ContDiffOn ℝ 2 g (HalfBall R))
    (hx : x ∈ HalfBall R) : d2 (f + g) i x = d2 f i x + d2 g i x := by
  unfold d2
  apply KWGT231Min527.second_add
  · have hc := hf.contDiffAt ((halfBall_open R).mem_nhds hx)
    have h : ContDiffAt ℝ 2 f (Function.update x i (x i)) := by simpa using hc
    exact h.comp (x i) (contDiff_update 2 x i).contDiffAt
  · have hc := hg.contDiffAt ((halfBall_open R).mem_nhds hx)
    have h : ContDiffAt ℝ 2 g (Function.update x i (x i)) := by simpa using hc
    exact h.comp (x i) (contDiff_update 2 x i).contDiffAt

theorem d2_smul (f : (Fin 3 → ℝ) → ℝ) (c : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    d2 (fun y => c * f y) i x = c * d2 f i x := by
  simp only [d2, deriv_const_mul_field]

theorem claplace_add {R : ℝ} {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffOn ℝ 2 f (HalfBall R)) (hg : ContDiffOn ℝ 2 g (HalfBall R))
    (hx : x ∈ HalfBall R) : claplace (f + g) x = claplace f x + claplace g x := by
  simp only [claplace, d2_add _ hf hg hx, Finset.sum_add_distrib]

theorem claplace_smul (f : (Fin 3 → ℝ) → ℝ) (c : ℝ) (x : Fin 3 → ℝ) :
    claplace (fun y => c * f y) x = c * claplace f x := by
  simp only [claplace, d2_smul, Finset.mul_sum]

theorem reflect_update (x : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) (hi : i ≠ 2) :
    reflect (Function.update x i t) = Function.update (reflect x) i t := by
  ext k
  fin_cases i <;> fin_cases k <;> simp_all [reflect]

theorem reflect_update_two (x : Fin 3 → ℝ) (t : ℝ) :
    reflect (Function.update x 2 t) = Function.update (reflect x) 2 (-t) := by
  ext k
  fin_cases k <;> simp [reflect]

theorem d2_reflect (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    d2 (fun y => f (reflect y)) i x = d2 f i (reflect x) := by
  by_cases hi : i = 2
  · subst i
    simp only [d2, reflect_update_two]
    let g : ℝ → ℝ := fun t => f (Function.update (reflect x) 2 t)
    change deriv (fun s => deriv (fun t => g (-t)) s) (x 2) =
      deriv (deriv g) (-(x 2))
    have hd (s : ℝ) : deriv (fun t => g (-t)) s = -deriv g (-s) := deriv_comp_neg g s
    simp_rw [hd]
    rw [deriv.neg, deriv_comp_neg]
    exact neg_neg _
  · simp only [d2, reflect_update x i _ hi]
    congr 1
    simp [reflect, hi]

theorem claplace_reflect (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    claplace (fun y => f (reflect y)) x = claplace f (reflect x) := by
  simp only [claplace, d2_reflect]

theorem claplace_slice_reflect (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    claplace (fun y => h (slicePoint p j (reflect y))) x =
      KWHGradGT313.lap h (slicePoint p j (reflect x)) := by
  exact (claplace_reflect (fun z => h (slicePoint p j z)) x).trans
    (claplace_slice h p j (reflect x))
end KWGT231Repair531
