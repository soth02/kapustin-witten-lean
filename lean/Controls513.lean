import Corollaries513
import BarrierJoin467
set_option autoImplicit false
noncomputable section
namespace KWLimit513
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 Filter
open scoped Topology ContDiff

theorem constant_bounds (a : ℝ) : LocalC2Bounds (fun _ _ => a) := by
  intro K hK hKH
  refine ⟨0, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨scalarHalfSpace, (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)), hKH,
      Set.Subset.rfl, contDiff_const.contDiffOn⟩
  · intro j hj
    refine ⟨‖a‖, ?_⟩
    intro n hn p hp
    cases j with
    | zero => simp only [norm_iteratedFDeriv_zero, le_refl]
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using norm_nonneg a
  · intro j hj eps heps
    refine ⟨1, by norm_num, ?_⟩
    intro n hn p hp q hq hpq
    cases j with
    | zero => simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, dist_self] using heps
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, dist_self] using heps

theorem constant_limit (a : ℝ) : C2Limit (fun _ _ => a) id (fun _ => a) := by
  refine ⟨strictMono_id, contDiff_const.contDiffOn, ?_⟩
  intro j hj U hU x hx
  refine ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall ?_⟩
  intro n y hy
  exact refl_mem_uniformity hU

theorem constant_value (a : ℝ) :
    LocalC2Bounds (fun _ _ => a) ∧ ∃ phi, C2Limit (fun _ _ => a) phi (fun _ => a) :=
  ⟨constant_bounds a, id, constant_limit a⟩

theorem no_equation_in_limit : ¬ (∀ (v : ℕ → Point → ℝ) (phi : ℕ → ℕ) (u : Point → ℝ),
    C2Limit v phi u → ∀ p ∈ scalarHalfSpace, residual u p = 0) := by
  intro h
  have hz := h (fun _ _ => 0) id (fun _ => 0) (constant_limit 0) (0,0,1) (by norm_num [scalarHalfSpace])
  norm_num [KWEJoin467.residual, classicalLap, KWEJoin467.coefficient_eq, fderiv_const] at hz
theorem no_order_in_limit : ¬ (∀ (v : ℕ → Point → ℝ) (phi : ℕ → ℕ)
    (u lo hi : Point → ℝ), C2Limit v phi u →
    ∀ p ∈ scalarHalfSpace, lo p ≤ u p ∧ u p ≤ hi p) := by
  intro h
  have hz := h (fun _ _ => 0) id (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (constant_limit 0) (0,0,1) (by norm_num [scalarHalfSpace])
  norm_num at hz
end KWLimit513
