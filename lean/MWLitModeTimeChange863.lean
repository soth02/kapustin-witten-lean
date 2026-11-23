import MWLitModeSolutionSubmodule856
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section
namespace MWLitModeTimeChange863
open Set Filter
open scoped Topology
open MWLitSpModeContract784

theorem germ_exp_pullback_derivative (n : Fin 3 → ℤ) (w : GermSpace n)
    (t : ℝ) (ht : -Real.log 4 < t) :
    HasDerivAt (fun s : ℝ => w.val (Real.exp (-s)))
      (-(Amode (w.val (Real.exp (-t)))) -
        Real.exp (-t) • Hmode n (w.val (Real.exp (-t)))) t := by
  have hw : IsHomogeneousModeSolution n w.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w.val).mp w.property
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have h_neg_t : -t < Real.log 4 := by linarith
  have hexp_lt : Real.exp (-t) < 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mp h_neg_t
  have hexp_mem : Real.exp (-t) ∈ Ioo (0 : ℝ) 4 := ⟨hexp_pos, hexp_lt⟩
  have hd_w : HasDerivAt w.val
      (((Real.exp (-t))⁻¹ • Amode + Hmode n) (w.val (Real.exp (-t)))) (Real.exp (-t)) :=
    hw.2.2.2.1 (Real.exp (-t)) hexp_mem
  have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
    ((hasDerivAt_neg' t).exp).congr_deriv (by ring)
  have hd_comp : HasDerivAt (fun s : ℝ => w.val (Real.exp (-s)))
      ((-Real.exp (-t)) • (((Real.exp (-t))⁻¹ • Amode + Hmode n) (w.val (Real.exp (-t))))) t :=
    HasDerivAt.scomp t hd_w hd_exp
  refine hd_comp.congr_deriv ?_
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_add, smul_smul]
  have h_inv : (-Real.exp (-t)) * (Real.exp (-t))⁻¹ = -1 := by
    rw [neg_mul, mul_inv_cancel₀ hexp_pos.ne']
  rw [h_inv, neg_one_smul, neg_smul, ← sub_eq_add_neg]

theorem germ_exp_bounded_continuous (n : Fin 3 → ℤ) (w : GermSpace n)
    (T : ℝ) (hT : -Real.log 4 < T) :
    ∃ U : BoundedContinuousFunction (Ici T) ModeState,
      ∀ t : Ici T, U t = w.val (Real.exp (-t.val)) := by
  have hw : IsHomogeneousModeSolution n w.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w.val).mp w.property
  rcases hw.2.2.2.2 with ⟨B, hw5⟩
  have hmem (t : Ici T) : Real.exp (-t.val) ∈ Ioo (0 : ℝ) 4 := by
    have h_neg : -t.val < Real.log 4 := by linarith [hT, show T ≤ t.val from t.property]
    exact ⟨Real.exp_pos (-t.val), (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mp h_neg⟩
  have hcont : Continuous (fun t : Ici T => w.val (Real.exp (-t.val))) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht : -Real.log 4 < t.val := lt_of_lt_of_le hT t.property
    exact (germ_exp_pullback_derivative n w t.val ht).continuousAt.comp
      continuous_subtype_val.continuousAt
  refine ⟨{ toFun := fun t : Ici T => w.val (Real.exp (-t.val))
            continuous_toFun := hcont
            map_bounded' := ⟨B + B, fun x y => ?_⟩ }, fun _ => rfl⟩
  calc dist (w.val (Real.exp (-x.val))) (w.val (Real.exp (-y.val)))
    _ = ‖w.val (Real.exp (-x.val)) - w.val (Real.exp (-y.val))‖ := dist_eq_norm _ _
    _ ≤ ‖w.val (Real.exp (-x.val))‖ + ‖w.val (Real.exp (-y.val))‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hw5 _ (hmem x)) (hw5 _ (hmem y))

theorem log_pullback_derivative (n : Fin 3 → ℤ) (T : ℝ) (u : ℝ → ModeState)
    (hu : ∀ t ∈ Ioi T, HasDerivAt u (-(Amode (u t)) - Real.exp (-t) • Hmode n (u t)) t)
    (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) (Real.exp (-T))) :
    HasDerivAt (fun z : ℝ => u (-Real.log z))
      ((y⁻¹ • Amode + Hmode n) (u (-Real.log y))) y := by
  have hlog_lt : Real.log y < -T := (Real.log_lt_iff_lt_exp hy.1).mpr hy.2
  have hlog_mem : -Real.log y ∈ Ioi T := by
    change T < -Real.log y
    linarith
  have hd_u : HasDerivAt u
      (-(Amode (u (-Real.log y))) -
        Real.exp (-(-Real.log y)) • Hmode n (u (-Real.log y)))
      (-Real.log y) :=
    hu (-Real.log y) hlog_mem
  have hd_log : HasDerivAt (fun z : ℝ => -Real.log z) (-y⁻¹) y :=
    (Real.hasDerivAt_log hy.1.ne').neg
  have hd_comp : HasDerivAt (fun z : ℝ => u (-Real.log z))
      ((-y⁻¹) • (-(Amode (u (-Real.log y))) -
        Real.exp (-(-Real.log y)) • Hmode n (u (-Real.log y)))) y :=
    HasDerivAt.scomp y hd_u hd_log
  refine hd_comp.congr_deriv ?_
  rw [neg_neg (Real.log y), Real.exp_log hy.1, smul_sub, smul_neg,
    neg_smul y⁻¹ (Amode (u (-Real.log y))), neg_neg, smul_smul]
  have h_inv : (-y⁻¹) * y = -1 := by
    rw [neg_mul, inv_mul_cancel₀ hy.1.ne']
  rw [h_inv, neg_one_smul, sub_neg_eq_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply]

end MWLitModeTimeChange863
