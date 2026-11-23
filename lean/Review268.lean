import Controls268
/-! Review 268 (reviewer-owned). R-GL: at the concrete carriers `D268 0 0 0` the consumer's `GLAt` holds on 264's
datum family and does NOT force x₀-periodicity (the conclusion of `gl257_forces_periodic` fails for the local T).
R-CEN: full environment census of every constant owned by the four submitted modules (defs included). -/
noncomputable section
open Set Metric
open scoped Classical

namespace KWMW268Review
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268W KWMW268N KWMW268C

theorem omega_in_box {p : Point} (hp : p ∈ Omega264 0) : p ∈ Q0box 0 := by
  obtain ⟨hb, hy⟩ := hp
  have ha : a 0 = 3 := by simp [a]
  have hb' : ‖KWTargetApproximation.boundaryPoint p‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  refine ⟨fun j => ?_, by linarith [hy.1], by linarith [hy.2]⟩
  have hj := (norm_le_pi_norm (KWTargetApproximation.boundaryPoint p) j).trans hb'
  have e : KWTargetApproximation.boundaryPoint p j = p (Fin.castSucc j) := by
    fin_cases j <;> rfl
  rw [e, Real.norm_eq_abs, abs_le] at hj
  rw [ha]; constructor <;> linarith [hj.1, hj.2]

/-- R-GL positive row: `GLAt` holds at `D268 0 0 0` for every admissible datum of 264's family. -/
theorem gl268_zero (lam : ℝ) :
    KWFinal233.GLAt lam Omega264 1 (KWMW248.Gt (D268 0 0 0)) (KWMW248.R1t (D268 0 0 0)) := by
  intro n _ w hw p hp
  have hG : KWMW248.Gt (D268 0 0 0) = 0 := by
    show (T268 0).comp ((0 : MSource 0 →ₗ[ℝ] MState 0).comp (extS268 0)) = 0
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  rw [hG, LinearMap.zero_apply, Pi.zero_apply]
  have hR : ∀ u, KWMW248.R1t (D268 0 0 0) u = T268 0 (ext268 0 u) := by
    intro u; simp [KWMW248.R1t, KWMW248.R1m, D268]
  rw [hR]
  show (0 : KWA1BackgroundInteraction.State) = correctionValue w p -
    T268 0 (ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) p
  by_cases hq : p ∈ Q0box 0
  · rw [realize_local 0 _ p hq]
    simp [KWReal196.cutR, if_pos hp]
  · rw [show T268 0 _ p = 0 from TV_off 0 _ hq]
    have : correctionValue w p = 0 := hw.2.1 p hp (fun hO => hq (omega_in_box hO))
    simp [this]

/-- R-GL control: `GLAt` at the local carriers does not force periodicity (contrast `c5_periodic_breaks`). -/
theorem gl268_not_periodic (lam : ℝ) :
    KWFinal233.GLAt lam Omega264 1 (KWMW248.Gt (D268 0 0 0)) (KWMW248.R1t (D268 0 0 0)) ∧
      ∃ w : Correction, OrdinaryDomainData (Omega264 0) lam w ∧
        ∃ p ∈ halfSpace, correctionValue w (KWMW257Review.sh p) ≠ correctionValue w p := by
  refine ⟨gl268_zero lam, wit, wit_domainData lam, c0, c0_half, ?_⟩
  have hsh : KWMW257Review.sh c0 ∉ closedBall c0 (1/40) := by
    intro hb
    have := coord_near hb 0
    simp [KWMW257Review.sh, KWMW257Review.e0, c0] at this
    norm_num at this
  rw [cv_zero hsh]
  exact fun e => wit_nonzero e.symm

end KWMW268Review

#print axioms KWMW268Review.omega_in_box
#print axioms KWMW268Review.gl268_zero
#print axioms KWMW268Review.gl268_not_periodic

open Lean Elab Command in
-- R-CEN: every constant whose defining module is one of the four submitted modules or this review module.
run_cmd do
  let env ← getEnv
  let mods : List Name := [`Carriers268, `Witness268, `Nonvac268, `Controls268, `Review268]
  let std : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut bad : Array String := #[]
  let mut perMod : Std.HashMap Name Nat := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if mods.contains m then
      total := total + 1
      perMod := perMod.insert m (perMod.getD m 0 + 1)
      let axs ← liftCoreM (collectAxioms n)
      for ax in axs do
        if !std.contains ax then bad := bad.push s!"{n}: {ax}"
  for m in mods do
    logInfo m!"CENSUS module={m} constants={perMod.getD m 0}"
  logInfo m!"CENSUS total_constants={total} nonstandard_or_sorry={bad.size}"
  for b in bad do logInfo m!"CENSUS NONSTANDARD {b}"
