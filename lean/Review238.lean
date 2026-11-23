import Controls238

/-! Reviewer control (review of job 238), owned by the review only.
R1 (missing object vs proof budget): the only other residual binder mentioning `R1t`, `hGL : GLAt`, holds for
`Gt := 0`, `R1t := LinearMap.id` at every weight, patch family and count (`gl_id`), and `final238_chi0`
elaborates at that pair with every R1t-free binder unchanged (`id_live`). Hence no Lean binder of the 233/238
assembly other than `hop` (equivalently `hrgain`) constrains `R1t` toward a weight gain: `hop` is an independent
analytic premise about an unconstructed map, not a consequence of the remaining Lean hypotheses. -/
noncomputable section
open Set

namespace KWReview238
open KWTargetPerturbation KWA3OrdinaryParametrix

theorem gl_id (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) :
    KWFinal233.GLAt lam Ω N 0 LinearMap.id := by
  intro n _ w _ p hp
  simp [KWReal196.cutR_apply _ _ _ p hp]

theorem id_live (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (A B : ℕ → ℝ → Source → StateField)
    (hsplit : KWFinal233.SplitAt (-1 + nu/2) Ω N 0 (KWRGain238.chi0 Qstar hQ) A B)
    (hnear : KWFinal233.HalfAt (-1 + nu/2) Ω N A) (hrem : KWFinal233.HalfAt (-1 + nu/2) Ω N B)
    (hop : KWRGain238.RGainOp (-1 + nu/2) Ω N LinearMap.id) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  KWRGain238.final238_chi0 nu Qstar hQ Ω N hP1 hP2 0 LinearMap.id (gl_id _ _ _) A B hsplit hnear hrem hop

theorem split_zero (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ) :
    KWFinal233.SplitAt lam Ω N 0 χ (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  intro n _ mu _ _ f _ _ p _
  simp [KWReal196.green]

theorem half_zero (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) :
    KWFinal233.HalfAt lam Ω N (fun _ _ _ => 0) := by
  intro n _ mu _ _ f _ _
  refine ⟨0, le_rfl, fun p _ => ?_, fun p _ q _ _ => ?_⟩ <;>
    simp [KWA3HolderSpace.normalizedField]

/-- R1 (strong form): at `Gt := 0`, `R1t := id`, `A = B := 0` every residual except `hop` is discharged, so on the
238 assembly the whole fixed-data hORD residual reduces to `RGainOp` for the identity, the bare weight gain of
domain data (false in general; refutation written only, see REVIEW.md). -/
theorem only_hop_id (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (hop : KWRGain238.RGainOp (-1 + nu/2) Ω N LinearMap.id) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  id_live nu Qstar hQ Ω N hP1 hP2 _ _ (split_zero _ _ _ _) (half_zero _ _ _) (half_zero _ _ _) hop

end KWReview238

open Lean Meta in
#eval show MetaM Unit from do
  IO.println "== Review238 census v1 =="
  let env ← getEnv
  for m in [`RGain238, `Controls238, `First238, `Closure238, `Census238] do
    match env.getModuleIdx? m with
    | none => IO.println s!"module={m} imported=false"
    | some idx =>
      let names := env.constants.map₁.toList.filterMap fun (n, _) =>
        if env.getModuleIdxFor? n == some idx then some n else none
      let mut nonstd : Array Name := #[]
      for n in names do
        for ax in (← Lean.collectAxioms n) do
          if !([``propext, ``Classical.choice, ``Quot.sound] : List Name).contains ax then nonstd := nonstd.push ax
      IO.println s!"module={m} imported=true count={names.length} nonstandard={nonstd.toList}"
  for n in [``KWReview238.gl_id, ``KWReview238.id_live, ``KWReview238.split_zero, ``KWReview238.half_zero, ``KWReview238.only_hop_id] do
    IO.println s!"decl={n} axioms={(← Lean.collectAxioms n).toList}"
  IO.println "== Review238 census exit =="
