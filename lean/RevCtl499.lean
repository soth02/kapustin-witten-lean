import Controls499
import Dictionary499
set_option autoImplicit false
noncomputable section
namespace KWE2499Rev
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology
open Filter Set

-- R-seam: literal instantiation of the accepted consumer's h2 binder by the new theorem.
theorem rev_seam (h1 : E1Lean) (hc : E2c491) (hd : E2d491) (hcal : HolderCalculus491) :
    ∃ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d ∧ ScalarData d :=
  KWEJoin467.scalarData_of_E12 h1 (e2Lean_of_E2cd hc hd hcal)

-- R-content: the typed Hoelder predicate rejects a discontinuous step on an interior ball.
noncomputable def step (p : Point) : ℝ := if 1 ≤ p.2.2 then 1 else 0

theorem step_not_localCH0 : ¬ LocalCH 0 step := by
  intro h
  have hB : eClosedBall ((0:ℝ),(0:ℝ),(1:ℝ)) (1/2) ⊆ scalarHalfSpace := by
    intro p hp
    change 0 < p.2.2
    change (p.1-0)^2 + (p.2.1-0)^2 + (p.2.2-1)^2 ≤ (1/2 : ℝ)^2 at hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  have hcont : ContinuousOn step (eClosedBall ((0:ℝ),(0:ℝ),(1:ℝ)) (1/2)) :=
    contDiffOn_zero.mp (h _ _ (by norm_num) hB).1
  set a : Point := ((0:ℝ),(0:ℝ),(1:ℝ))
  have ha : a ∈ eClosedBall a (1/2) := by norm_num [a, eClosedBall, sqDist]
  have hlim : Tendsto (fun t : ℝ => ((0:ℝ),(0:ℝ),1 - t)) (𝓝[>] (0:ℝ))
      (𝓝[eClosedBall a (1/2)] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => ((0:ℝ),(0:ℝ),1 - t)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa [a] using this
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
      obtain ⟨h0, h1⟩ := ht
      show (0-0)^2 + (0-0)^2 + ((1-t)-1)^2 ≤ (1/2:ℝ)^2
      nlinarith
  have hT := (hcont a ha).tendsto.comp hlim
  have hval : ∀ᶠ t in 𝓝[>] (0:ℝ), (step ∘ fun t : ℝ => ((0:ℝ),(0:ℝ),1 - t)) t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : ¬ (1 ≤ 1 - t) := by linarith [show (0:ℝ) < t from ht]
    simp [step, this]
  have h0 : step a = 0 :=
    tendsto_nhds_unique (hT.congr' hval) tendsto_const_nhds
  simp [step, a] at h0

end KWE2499Rev

open Lean Elab Command in
run_cmd do
  let ci ← getConstInfo `KWE2499.e2Lean_of_E2cd
  let mut ty := ci.type
  let mut doms : Array Expr := #[]
  while ty.isForall do
    let .forallE _ d b _ := ty | break
    doms := doms.push d; ty := b
  unless ty == mkConst `KWEJoin467.E2Lean do throwError "conclusion is not the constant KWEJoin467.E2Lean"
  unless doms == #[mkConst `KWE2499.E2c491, mkConst `KWE2499.E2d491, mkConst `KWE2499.HolderCalculus491] do
    throwError "unexpected binders"
  let some m := (← getEnv).getModuleIdxFor? `KWEJoin467.E2Lean | throwError "no module"
  logInfo m!"R-concl: e2Lean_of_E2cd binders = [E2c491, E2d491, HolderCalculus491]; conclusion = const KWEJoin467.E2Lean from module {(← getEnv).header.moduleNames[m.toNat]!}"
#print axioms KWE2499Rev.rev_seam
#print axioms KWE2499Rev.step_not_localCH0
