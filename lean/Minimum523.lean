import First523
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open Set
open scoped Topology
namespace KWGT231MinA

theorem halfBall_open (R : ℝ) : IsOpen (HalfBall R) := by
  exact (isOpen_lt (by fun_prop : Continuous (fun x : Fin 3 → ℝ =>
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : Fin 3 → ℝ => x 2)))

theorem halfBall_compact (R : ℝ) (hR : 0 < R) : IsCompact (closure (HalfBall R)) := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => -R) (fun _ => R))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' := hx.1
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  constructor
  · intro i
    fin_cases i <;> dsimp <;> nlinarith
  · intro i
    fin_cases i <;> dsimp <;> nlinarith

theorem laplace_nonneg_at_min {R : ℝ} {v : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hx : x ∈ HalfBall R)
    (hv : ContDiffOn ℝ 2 v (HalfBall R)) (hm : IsLocalMin v x) :
    0 ≤ claplace v x := by
  apply Finset.sum_nonneg
  intro i hi
  have hu : ContDiff ℝ 2 (Function.update x i) := contDiff_update 2 x i
  have hvc : ContDiffAt ℝ 2 v x := (hv x hx).contDiffAt ((halfBall_open R).mem_nhds hx)
  have hcomp : ContDiffAt ℝ 2 (fun s => v (Function.update x i s)) (x i) := by
    have hv' : ContDiffAt ℝ 2 v (Function.update x i (x i)) := by simpa using hvc
    exact hv'.comp (x i) hu.contDiffAt
  have hm' : IsLocalMin v (Function.update x i (x i)) := by simpa using hm
  exact second_deriv_nonneg hcomp (hm'.comp_continuous hu.continuous.continuousAt)

noncomputable def StrictHalfBallMinPrinciple : Prop :=
  ∀ (R : ℝ) (v : (Fin 3 → ℝ) → ℝ), 0 < R →
    ContinuousOn v (closure (HalfBall R)) →
    ContDiffOn ℝ 2 v (HalfBall R) →
    (∀ x ∈ HalfBall R, claplace v x < 0) →
    (∀ x ∈ frontier (HalfBall R), 0 ≤ v x) →
    ∀ x ∈ HalfBall R, 0 ≤ v x

theorem strictHalfBallMinPrinciple : StrictHalfBallMinPrinciple := by
  intro R v hR hc hd hl hb x hx
  by_contra hn
  have hvx : v x < 0 := lt_of_not_ge hn
  obtain ⟨y, hy, hmin⟩ := (halfBall_compact R hR).exists_isMinOn
    ⟨x, subset_closure hx⟩ hc
  have hvy : v y < 0 := lt_of_le_of_lt (hmin (subset_closure hx)) hvx
  have hyin : y ∈ HalfBall R := by
    by_contra hyout
    have hyf : y ∈ frontier (HalfBall R) := by
      rw [frontier, (halfBall_open R).interior_eq]
      exact ⟨hy, hyout⟩
    exact (not_lt_of_ge (hb y hyf)) hvy
  have hm : IsLocalMin v y := hmin.isLocalMin
    (Filter.mem_of_superset ((halfBall_open R).mem_nhds hyin) subset_closure)
  exact (not_lt_of_ge (laplace_nonneg_at_min hyin hd hm)) (hl y hyin)
end KWGT231MinA
