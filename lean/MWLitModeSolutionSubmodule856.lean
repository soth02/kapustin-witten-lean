import MWLitSpModeContract784
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace MWLitModeSolutionSubmodule856
open MWLitSpModeContract784

theorem homogeneous_zero (n : Fin 3 → ℤ) :
    IsHomogeneousModeSolution n (0 : ℝ → ModeState) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, continuousWithinAt_const, ?_, 0, fun y _ => ?_⟩
  · intro y _
    change HasDerivAt (fun _ : ℝ => (0 : ModeState)) ((y⁻¹ • Amode + Hmode n) 0) y
    rw [ContinuousLinearMap.map_zero]
    exact hasDerivAt_const y (0 : ModeState)
  · change ‖(0 : ModeState)‖ ≤ 0
    rw [norm_zero]

theorem homogeneous_add (n : Fin 3 → ℤ) (w v : ℝ → ModeState)
    (hw : IsHomogeneousModeSolution n w) (hv : IsHomogeneousModeSolution n v) :
    IsHomogeneousModeSolution n (w + v) := by
  rcases hw with ⟨hw1, hw2, hw3, hw4, Bw, hw5⟩
  rcases hv with ⟨hv1, hv2, hv3, hv4, Bv, hv5⟩
  refine ⟨?_, ?_, hw3.add hv3, ?_, Bw + Bv, ?_⟩
  · intro hn y
    change w y 1 + v y 1 = 0
    rw [hw1 hn y, hv1 hn y, add_zero]
  · intro y hy
    have hwy : w y = 0 := hw2 hy
    have hvy : v y = 0 := hv2 hy
    change w y + v y = 0
    rw [hwy, hvy, add_zero]
  · intro y hy
    change HasDerivAt (fun x => w x + v x) ((y⁻¹ • Amode + Hmode n) (w y + v y)) y
    rw [ContinuousLinearMap.map_add]
    exact (hw4 y hy).add (hv4 y hy)
  · intro y hy
    change ‖w y + v y‖ ≤ Bw + Bv
    exact (norm_add_le (w y) (v y)).trans (add_le_add (hw5 y hy) (hv5 y hy))

theorem homogeneous_smul (n : Fin 3 → ℤ) (c : ℝ) (w : ℝ → ModeState)
    (hw : IsHomogeneousModeSolution n w) :
    IsHomogeneousModeSolution n (c • w) := by
  rcases hw with ⟨hw1, hw2, hw3, hw4, Bw, hw5⟩
  refine ⟨?_, ?_, hw3.const_smul c, ?_, |c| * Bw, ?_⟩
  · intro hn y
    change c • w y 1 = 0
    rw [hw1 hn y, smul_zero]
  · intro y hy
    have hwy : w y = 0 := hw2 hy
    change c • w y = 0
    rw [hwy, smul_zero]
  · intro y hy
    change HasDerivAt (fun x => c • w x) ((y⁻¹ • Amode + Hmode n) (c • w y)) y
    rw [ContinuousLinearMap.map_smul]
    exact (hw4 y hy).const_smul c
  · intro y hy
    change ‖c • w y‖ ≤ |c| * Bw
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw5 y hy) (abs_nonneg c)

theorem mem_germSpace_iff (n : Fin 3 → ℤ) (w : ℝ → ModeState) :
    w ∈ GermSpace n ↔ IsHomogeneousModeSolution n w := by
  let S : Submodule ℝ (ℝ → ModeState) :=
    { carrier := {v | IsHomogeneousModeSolution n v}
      add_mem' := fun {a b} ha hb => homogeneous_add n a b ha hb
      zero_mem' := homogeneous_zero n
      smul_mem' := fun c {a} ha => homogeneous_smul n c a ha }
  have hS : GermSpace n = S := Submodule.span_eq S
  rw [hS]
  rfl

end MWLitModeSolutionSubmodule856
