import Calculus505
import RevCtl499
set_option autoImplicit false
noncomputable section
namespace KWE2505
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology

noncomputable def coord (p : Point) : ℝ := p.1

theorem coord_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) coord := contDiff_fst

theorem coord_nonconstant : coord ((0:ℝ),0,1) ≠ coord ((1:ℝ),0,1) := by norm_num [coord]

theorem step_not_localCH0 : ¬ LocalCH 0 KWE2499Rev.step := KWE2499Rev.step_not_localCH0

noncomputable def CHMut2 (f : Point → ℝ) (s : Set Point) : Prop :=
  ContDiffOn ℝ 0 f s ∧ ∀ j : ℕ, j ≤ 0 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ s, ∀ q ∈ s,
      ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j f q‖ ≤
        C * (Real.sqrt (sqDist p q)) ^ (2 : ℝ)

theorem coord_mutant_refuted : ¬ CHMut2 coord (eClosedBall ((0:ℝ),0,1) (1/2)) := by
  intro h
  obtain ⟨C,hC,hbound⟩ := h.2 0 (by omega)
  let t : ℝ := 1 / (4*(C+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hmul : t * (4*(C+1)) = 1 := by dsimp [t]; field_simp
  have ht4 : t ≤ 1/4 := by nlinarith
  have hp : ((t:ℝ),0,1) ∈ eClosedBall ((0:ℝ),0,1) (1/2) := by
    change (t-0)^2+(0-0)^2+(1-1)^2 ≤ (1/2:ℝ)^2
    nlinarith
  have hq : ((0:ℝ),0,1) ∈ eClosedBall ((0:ℝ),0,1) (1/2) := by norm_num [eClosedBall,sqDist]
  have hb := hbound ((t:ℝ),0,1) hp ((0:ℝ),0,1) hq
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at hb
  have hs : sqDist ((t:ℝ),0,1) ((0:ℝ),0,1) = t^2 := by simp [sqDist]
  rw [hs, Real.rpow_two, Real.sq_sqrt (sq_nonneg t)] at hb
  change ‖t-0‖ ≤ C*t^2 at hb
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos ht] at hb
  have hc : C*t < 1 := by nlinarith
  nlinarith [mul_pos ht (sub_pos.mpr hc)]

theorem exponent_two_clause_false :
    ¬ (∀ f : Point → ℝ, ContDiffOn ℝ 2 f scalarHalfSpace →
      ∀ a r, 0 < r → eClosedBall a r ⊆ scalarHalfSpace → CHMut2 f (eClosedBall a r)) := by
  intro h
  apply coord_mutant_refuted
  apply h coord (coord_smooth.of_le two_le_infty).contDiffOn _ _ (by norm_num)
  exact interior_ball ((0:ℝ),0,1) (by norm_num [scalarHalfSpace])
end KWE2505
