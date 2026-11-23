import Imports499
set_option autoImplicit false
noncomputable section
namespace KWE2499
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467
open scoped ContDiff Topology

theorem eClosedBall_mem_nhds (a : Point) {r : ℝ} (hr : 0 < r) :
    eClosedBall a r ∈ nhds a := by
  have hc : Continuous (fun p : Point => sqDist p a) := by
    unfold sqDist
    fun_prop
  have ho : IsOpen {p : Point | sqDist p a < r^2} :=
    isOpen_lt hc continuous_const
  have ha : a ∈ {p : Point | sqDist p a < r^2} := by
    simp only [Set.mem_setOf_eq, sqDist, sub_self, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    positivity
  exact Filter.mem_of_superset (ho.mem_nhds ha) (fun p hp => (show sqDist p a ≤ r^2 from le_of_lt hp))

theorem interior_ball (a : Point) (ha : a ∈ scalarHalfSpace) :
    eClosedBall a (a.2.2/2) ⊆ scalarHalfSpace := by
  intro p hp
  change 0 < a.2.2 at ha
  change 0 < p.2.2
  change (p.1-a.1)^2 + (p.2.1-a.2.1)^2 + (p.2.2-a.2.2)^2 ≤ (a.2.2/2)^2 at hp
  nlinarith [sq_nonneg (p.1-a.1), sq_nonneg (p.2.1-a.2.1)]

theorem localCH_contDiffOn {k : ℕ} {u : Point → ℝ} (h : LocalCH k u) :
    ContDiffOn ℝ k u scalarHalfSpace := by
  intro a ha
  have hr : 0 < a.2.2/2 := by change 0 < a.2.2 at ha; positivity
  exact ((h a (a.2.2/2) hr (interior_ball a ha)).1.contDiffAt
    (eClosedBall_mem_nhds a hr)).contDiffWithinAt

theorem rhs_C2 {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : ContDiffOn ℝ 2 u scalarHalfSpace) :
    ContDiffOn ℝ 2 (rhs u) scalarHalfSpace := by
  exact (hQ.of_le two_le_infty).neg.mul ((contDiffOn_const.mul hu).exp)

theorem equation_rhs {u : Point → ℝ}
    (heq : ∀ p ∈ scalarHalfSpace, residual u p = 0) :
    ∀ p ∈ scalarHalfSpace, classicalLap u p = rhs u p := by
  intro p hp
  have h := heq p hp
  unfold KWEJoin467.residual at h
  unfold rhs
  linarith

theorem local_bootstrap (hc : E2c491) (hd : E2d491) (hcal : HolderCalculus491)
    {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : ContDiffOn ℝ 2 u scalarHalfSpace)
    (heq : ∀ p ∈ scalarHalfSpace, residual u p = 0) :
    ∀ n : ℕ, LocalCH (2*n+2) u := by
  intro n
  induction n with
  | zero => exact hc u (rhs u) hu (equation_rhs heq) (hcal.1 (rhs u) (rhs_C2 hQ hu))
  | succ n ih =>
    have hg := hd (2*n+2) (by omega) u (rhs u) hu (equation_rhs heq) (hcal.2 (2*n+2) u hQ ih)
    convert hg using 1 <;> omega

theorem e2Lean_of_E2cd (hc : E2c491) (hd : E2d491) (hcal : HolderCalculus491) :
    E2Lean := by
  intro u hQ hu heq
  apply contDiffOn_infty.mpr
  intro n
  have hn := localCH_contDiffOn (local_bootstrap hc hd hcal hQ hu heq n)
  apply hn.of_le
  exact_mod_cast (show n ≤ 2*n+2 by omega)

theorem scalarData_of_E1cd (h1 : E1Lean) (hc : E2c491) (hd : E2d491)
    (hcal : HolderCalculus491) :
    ∃ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d ∧ ScalarData d :=
  scalarData_of_E12 h1 (e2Lean_of_E2cd hc hd hcal)
end KWE2499
