import Phys321
import ReviewControls284
import A1CoefficientControls
/-! Job 306 controls. C1: the 284 r-scaled family is not identically the new `Lm` (on the Dsub field `uY`).
C2: the new `Lm` is nonzero on the ext268-image of the coordinate fixture `(coordinateField, 0)`. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL0321C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0284 KWL0321

/-- (C1) non-universality: some member of 284's `L0 k σ c` differs from `PhysLm hL k`. -/
theorem c1_family_ne (hL : PstdLin306) (k : ℕ) :
    ∃ (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val), L0 k σ c ≠ PhysLm hL k := by
  obtain ⟨c, hc⟩ := KWL0284C.exists_coeff
  by_contra h
  push_neg at h
  have e := congrFun (congrArg (fun F => F (KWL0284R.uY k)) ((h 0 0).trans (h 0 c).symm)) (KWL0284R.m35 k)
  simp only [KWL0284R.L0_uY] at e
  simp [map_smul, hc] at e
  exact hc ((smul_eq_zero.mp e.symm).resolve_left (by norm_num))

noncomputable def wC : Correction := (KWA1CoefficientControls.coordinateField, 0)

theorem wC_diff (q : Point) : DifferentiableAt ℝ (correctionValue wC) q := by
  refine DifferentiableAt.prodMk ?_ ?_
  · refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    by_cases h : i = 0 ∧ j = 0
    · simp only [KWA1CoefficientControls.coordinateField, wC, if_pos h]
      exact (differentiableAt_apply 0 q)
    · simp only [KWA1CoefficientControls.coordinateField, wC, if_neg h]
      exact differentiableAt_const _
  · show DifferentiableAt ℝ (fun _ => (0 : KWStaticKWAlgebra.Fields)) q
    exact differentiableAt_const _

def uC (k : ℕ) : MState k := ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue wC))

theorem uC_mem (k : ℕ) : uC k ∈ DomT k := fun q hq =>
  ((wC_diff q).congr_of_eventuallyEq (T_ext_ev k wC hq)).differentiableWithinAt

theorem ip_mem (k : ℕ) : KWA1CoefficientControls.interiorPoint ∈ Q0box k := by
  have ha := a_pos k
  refine ⟨fun j => ?_, ?_, ?_⟩
  · fin_cases j <;> simp [KWA1CoefficientControls.interiorPoint] <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  · simp [KWA1CoefficientControls.interiorPoint]
  · simp [KWA1CoefficientControls.interiorPoint]

/-- (C2) non-vacuity: `PhysLm hL k (uC k)` has gauge-row component `1` at the chart preimage of `(0,0,0,1)`. -/
theorem c2_value (hL : PstdLin306) (k : ℕ) :
    PhysLm hL k (uC k) (proj k _ (Q0box_y (ip_mem k))) 7 0 = 1 := by
  rw [PhysLm_eq hL k (uC_mem k), KWMW268N.chart_proj k (ip_mem k)]
  unfold physT
  rw [if_pos (ip_mem k), Pstd_local _ wC _ (T_ext_ev k wC (ip_mem k)) (wC_diff _)]
  exact KWA1CoefficientControls.physical_gauge_nonzero _

theorem c2_ne_zero (hL : PstdLin306) (k : ℕ) : PhysLm hL k (uC k) ≠ 0 := by
  intro h
  have := c2_value hL k
  rw [h] at this
  simp at this

end KWL0321C
