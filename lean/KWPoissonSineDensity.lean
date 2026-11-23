import KWPoissonModes
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open Set KWBoxLinear KWCoordinateLaplacian
namespace KWPoisson
noncomputable def modes (n : ℕ) : Submodule ℝ (Field n) := Submodule.span ℝ (range (modeField n))
theorem in_modes (n : ℕ) (m : Fin 3 → ℤ) : modeField n m ∈ modes n := Submodule.subset_span ⟨m,rfl⟩
theorem modes_solve {n : ℕ} (hn : 0 < n) : modes n ≤ solvable n :=
  Submodule.span_le.mpr (fun _ ⟨m,e⟩ => e ▸ mode_solvable hn m)

noncomputable def cosField (n : ℕ) (i : Fin 3) : Field n :=
  onBox n (fun p => Real.cos (angle n i p)) (Real.continuous_cos.comp (angle_smooth n i).continuous)

theorem mode_sines (n : ℕ) (m : Fin 3 → ℤ) (x : domain n) : modeField n m x =
    Real.sin (m 0*angle n 0 x) * Real.sin (m 1*angle n 1 x) * Real.sin (m 2*angle n 2 x) := by
  rw [← wave_eq,← wave_eq,← wave_eq]
  rfl

private theorem trig (m t : ℝ) : Real.cos t * Real.sin (m*t) =
    (1/2:ℝ)*(Real.sin ((m+1)*t)+Real.sin ((m-1)*t)) := by
  rw [add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]
  ring

theorem shift_mode (n : ℕ) (i : Fin 3) (m : Fin 3 → ℤ) :
    cosField n i * modeField n m = (1/2 : ℝ) •
    (modeField n (Function.update m i (m i+1)) + modeField n (Function.update m i (m i-1))) := by
  ext x
  fin_cases i
  · change cosField n 0 x*modeField n m x = (1/2:ℝ)*(modeField n (Function.update m 0 (m 0+1)) x + modeField n (Function.update m 0 (m 0-1)) x)
    simp only [mode_sines,cosField,onBox,ContinuousMap.coe_mk,Function.update_self,Function.update_of_ne (by decide : (0:Fin 3) ≠ 1),Function.update_of_ne (by decide : (0:Fin 3) ≠ 2),Function.update_of_ne (by decide : (1:Fin 3) ≠ 0),Function.update_of_ne (by decide : (1:Fin 3) ≠ 2),Function.update_of_ne (by decide : (2:Fin 3) ≠ 0),Function.update_of_ne (by decide : (2:Fin 3) ≠ 1),Int.cast_add,Int.cast_sub,Int.cast_one,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
    have e := trig (↑(m 0)) (angle n 0 x)
    linear_combination (norm := ring_nf) (Real.sin (↑(m 1)*angle n 1 x))*(Real.sin (↑(m 2)*angle n 2 x))*e
  · change cosField n 1 x*modeField n m x = (1/2:ℝ)*(modeField n (Function.update m 1 (m 1+1)) x + modeField n (Function.update m 1 (m 1-1)) x)
    simp only [mode_sines,cosField,onBox,ContinuousMap.coe_mk,Function.update_self,Function.update_of_ne (by decide : (0:Fin 3) ≠ 1),Function.update_of_ne (by decide : (0:Fin 3) ≠ 2),Function.update_of_ne (by decide : (1:Fin 3) ≠ 0),Function.update_of_ne (by decide : (1:Fin 3) ≠ 2),Function.update_of_ne (by decide : (2:Fin 3) ≠ 0),Function.update_of_ne (by decide : (2:Fin 3) ≠ 1),Int.cast_add,Int.cast_sub,Int.cast_one,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
    have e := trig (↑(m 1)) (angle n 1 x)
    linear_combination (norm := ring_nf) (Real.sin (↑(m 0)*angle n 0 x))*(Real.sin (↑(m 2)*angle n 2 x))*e
  · change cosField n 2 x*modeField n m x = (1/2:ℝ)*(modeField n (Function.update m 2 (m 2+1)) x + modeField n (Function.update m 2 (m 2-1)) x)
    simp only [mode_sines,cosField,onBox,ContinuousMap.coe_mk,Function.update_self,Function.update_of_ne (by decide : (0:Fin 3) ≠ 1),Function.update_of_ne (by decide : (0:Fin 3) ≠ 2),Function.update_of_ne (by decide : (1:Fin 3) ≠ 0),Function.update_of_ne (by decide : (1:Fin 3) ≠ 2),Function.update_of_ne (by decide : (2:Fin 3) ≠ 0),Function.update_of_ne (by decide : (2:Fin 3) ≠ 1),Int.cast_add,Int.cast_sub,Int.cast_one,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
    have e := trig (↑(m 2)) (angle n 2 x)
    linear_combination (norm := ring_nf) (Real.sin (↑(m 0)*angle n 0 x))*(Real.sin (↑(m 1)*angle n 1 x))*e

private noncomputable def multipliers (n : ℕ) : Subalgebra ℝ (Field n) where
  carrier := {a | ∀ u ∈ modes n, a*u ∈ modes n}
  algebraMap_mem' c u hu := by
    have e : algebraMap ℝ (Field n) c * u = c • u := by ext x; simp
    exact e ▸ (modes n).smul_mem c hu
  add_mem' := by
    intro a b ha hb u hu
    rw [add_mul]
    exact (modes n).add_mem (ha u hu) (hb u hu)
  mul_mem' := by
    intro a b ha hb u hu
    rw [mul_assoc]
    exact ha _ (hb u hu)

private theorem cosine_mult (n : ℕ) (i : Fin 3) : cosField n i ∈ multipliers n := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m,rfl⟩ := hw
    rw [shift_mode]
    exact (modes n).smul_mem _ ((modes n).add_mem (in_modes _ _) (in_modes _ _))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact (modes n).add_mem ha hb
  | smul c a _ h =>
    rw [mul_smul_comm]
    exact (modes n).smul_mem _ h

private theorem separates {n : ℕ} (hn : 0 < n) : (multipliers n).SeparatesPoints := by
  intro x y hxy
  have e : ∃ i, cosField n i x ≠ cosField n i y := by
    by_contra! eq
    have eqc (i : Fin 3) : coord i x = coord i y := by
      have eq' := Real.strictAntiOn_cos.injOn (angle_mem hn i x) (angle_mem hn i y) (eq i)
      unfold angle at eq'
      exact sub_left_inj.mp (mul_left_cancel₀ (speed_pos hn i).ne' eq')
    exact hxy (Subtype.ext (Prod.ext (eqc 0) (Prod.ext (eqc 1) (eqc 2))))
  obtain ⟨i,hi⟩ := e
  exact ⟨_,⟨cosField n i,cosine_mult _ _,rfl⟩,hi⟩

noncomputable def gate (n : ℕ) : Field n := modeField n (fun _ => 1)
theorem gate_formula (n : ℕ) (x : domain n) :
    gate n x = Real.sin (angle n 0 x)*Real.sin (angle n 1 x)*Real.sin (angle n 2 x) := by
  simp [gate,mode_sines]
theorem gate_bounds {n : ℕ} (hn : 0 < n) (x : domain n) : gate n x ∈ Icc 0 1 := by
  rw [gate_formula]
  have h (i : Fin 3) := Real.sin_nonneg_of_mem_Icc (angle_mem hn i x)
  exact ⟨mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2),
    (mul_le_mul (mul_le_mul (Real.sin_le_one _) (Real.sin_le_one _) (h 1) zero_le_one)
      (Real.sin_le_one _) (h 2) (by norm_num)).trans (by norm_num)⟩
theorem gate_pos {n : ℕ} (hn : 0 < n) (x : domain n) (hx : x.val ∈ interior (domain n)) : 0 < gate n x := by
  rw [gate_formula]
  have h (i : Fin 3) := Real.sin_pos_of_pos_of_lt_pi (angle_in hn i hx).1 (angle_in hn i hx).2
  exact mul_pos (mul_pos (h 0) (h 1)) (h 2)

/-- Approximate the damped continuous forcing uniformly by a finite sum of exact Dirichlet modes.
The same damping factor works for every forcing on this box. -/
theorem approximate {n : ℕ} (hn : 0 < n) (f : Field n) {s : ℝ} (hs : 0 < s) :
    ∃ g ∈ modes n, ∀ x : domain n, |g x - gate n x/(gate n x+s)*f x| ≤ s := by
  let F : Field n := ⟨fun x => f x/(gate n x+s), f.continuous.div ((gate n).continuous.add continuous_const)
    (fun x => (add_pos_of_nonneg_of_pos (gate_bounds hn x).1 hs).ne')⟩
  obtain ⟨a,ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    _ (separates hn) F s hs
  refine ⟨a.val*gate n,a.property _ (in_modes _ _),?_⟩
  intro x
  have e : |a.val x-F x| ≤ s := ((a.val-F).norm_coe_le_norm x).trans ha.le
  have h := mul_le_mul (gate_bounds hn x).2 e (abs_nonneg _) zero_le_one
  rw [one_mul] at h
  change |a.val x*gate n x-gate n x/(gate n x+s)*f x| ≤ s
  rw [show a.val x*gate n x-gate n x/(gate n x+s)*f x = gate n x*(a.val x-F x) by dsimp [F]; ring,
    abs_mul,abs_of_nonneg (gate_bounds hn x).1]
  exact h

end KWPoisson
