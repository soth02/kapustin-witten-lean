import Real196
import Loc196
import Gain214
import A3OrdinaryCalculusImport

/-!
# Job 233: ORDINARY-CALCULUS-FINAL-Lean (shared binders)

At the fixed data of review 227 (`R = KWA4NahmPhysicalConnection.standardReference`,
`lam = -1 + nu/2`, `gam = 1/3`, patches `Ω`, count `N`, OCI P1-P2), from ONE pair of linear maps
`Gt`, `R1t` and the named residual binders
* `hGL`   : the `hGL` premise of `KWReal196.real196` for this `Gt`, `R1t` (written: review 211);
* `hsplit`, `hnear`, `hrem` : the premises of `KWGain214.gain_sum` for `KWReal196.green halfSpace χ Gt`,
  for EVERY `χ` with `KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ`
  (near/remote halves `A χ`, `B χ` indexed by `χ`; written: reviews 198/199/204);
* `hrgain` : the `remainder_gain` field for `KWReal196.remainder halfSpace χ R1t`, for EVERY such `χ`
  (written: review 198 :28-29),
the ten-field `KWA3OrdinaryIteration.FixedOrdinaryCalculus` is inhabited (`final233`), and the
residual family for every admissible datum yields `KWA3OrdinaryCalculusImport.OrdinaryCalculus nu`
(`ordinaryCalculus233`) and the `hORD` premise of `minimum_kw_target_of_deep` (`hORD233`).
No binder is guarded by `ValidData d` / `ScalarData d`: none mentions the KW datum `d`.
-/

noncomputable section
open Set

namespace KWFinal233
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- `hsplit` of `KWGain214.gain_sum` at `green := KWReal196.green halfSpace χ Gt`. -/
noncomputable def SplitAt (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (Gt : Source →ₗ[ℝ] StateField) (χ : Point → ℝ)
    (A B : ℕ → ℝ → Source → StateField) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
      EqOn (KWReal196.green halfSpace χ Gt f) (A n mu f + B n mu f) (Ω (n + 1))

/-- `hnear` / `hrem` of `KWGain214.gain_sum` (one half `A`). -/
noncomputable def HalfAt (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (A : ℕ → ℝ → Source → StateField) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
    SupportedInHalfSpace (Ω n) f → KWA3HolderSpace.WeightedHolderOn (Ω n) (mu - 1) (1/3) f →
      KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (A n mu f)

/-- `hGL` of `KWReal196.real196` at `R = standardReference`. -/
noncomputable def GLAt (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (Gt : Source →ₗ[ℝ] StateField)
    (R1t : StateField →ₗ[ℝ] StateField) : Prop :=
  ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    EqOn (Gt (KWReal196.cutR halfSpace (fun _ => (1 : ℝ))
        (KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference w)))
      (fun p => correctionValue w p - R1t (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) p)
      halfSpace

/-- `remainder_gain` of `KWA3OrdinaryIteration.FixedOrdinaryCalculus` for `KWReal196.remainder halfSpace χ R1t`. -/
noncomputable def RGainAt (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (R1t : StateField →ₗ[ℝ] StateField)
    (χ : Point → ℝ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (KWReal196.remainder halfSpace χ R1t (correctionValue w))

/-- The OCI P1 clause of `OrdinaryCalculus` (A3OrdinaryCalculusImport.lean:26-27). -/
noncomputable def P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) : Prop :=
  ∀ n, KWA3HolderSpace.HeightPatch (Ω n) ∧ IsOpen (halfSpace \ Ω n) ∧
    ∀ p ∈ Ω n, KWTargetApproximation.boundaryPoint p ∈ Qstar

/-- Primary assembly at fixed data: all ten fields from `foc196` + `gain_sum`, one `Gt`, one `R1t`. -/
theorem final233 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hGL : GLAt (-1 + nu/2) Ω N Gt R1t)
    (A B : (Point → ℝ) → ℕ → ℝ → Source → StateField)
    (hsplit : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      SplitAt (-1 + nu/2) Ω N Gt χ (A χ) (B χ))
    (hnear : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      HalfAt (-1 + nu/2) Ω N (A χ))
    (hrem : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      HalfAt (-1 + nu/2) Ω N (B χ))
    (hrgain : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      RGainAt (-1 + nu/2) Ω N R1t χ) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) := by
  have hpatch : ∀ n < N, ∀ p ∈ Ω n,
      KWTargetApproximation.boundaryPoint p ∈ Qstar ∧ p 3 ∈ Icc (0 : ℝ) 1 := by
    intro n _ p hp
    exact ⟨(hP1 n).2.2 p hp, le_of_lt ((hP1 n).1 p hp).1, ((hP1 n).1 p hp).2⟩
  obtain ⟨χ, hU, _hresp, hleft⟩ := KWReal196.real196_loc Qstar univ hQ isOpen_univ (subset_univ _)
    KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) Ω N hpatch
    (fun n _ => (hP1 n).2.1) Gt R1t hGL
  exact ⟨KWReal196.foc196 KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N χ Gt R1t
    (by norm_num) (by norm_num) (fun n _ => (hP1 n).1) (fun n _ => hP2 n) hleft
    (KWGain214.gain_sum (KWReal196.green halfSpace χ Gt) Ω N (-1 + nu/2) (1/3) (A χ) (B χ)
      (hsplit χ hU) (hnear χ hU) (hrem χ hU))
    (hrgain χ hU)⟩

/-- The residual family at one datum (Qstar, Ω, N): exactly the binders of `final233`. -/
noncomputable def ResidualsAt (nu : ℝ) (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  GLAt (-1 + nu/2) Ω N Gt R1t ∧
  ∃ A B : (Point → ℝ) → ℕ → ℝ → Source → StateField,
    ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      SplitAt (-1 + nu/2) Ω N Gt χ (A χ) (B χ) ∧ HalfAt (-1 + nu/2) Ω N (A χ) ∧
      HalfAt (-1 + nu/2) Ω N (B χ) ∧ RGainAt (-1 + nu/2) Ω N R1t χ

/-- Re-export: the `nu`-instance of `KWA3OrdinaryCalculusImport.OrdinaryCalculus` from ONE `Gt`, `R1t`
and the residual family at every admissible datum (the P3 cutoff clause is not used). -/
theorem ordinaryCalculus233 (nu : ℝ) (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hres : 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ResidualsAt nu Gt R1t Qstar Ω N) :
    KWA3OrdinaryCalculusImport.OrdinaryCalculus nu := by
  intro h0 h1 Qstar hQ Ω N hP1 hP2 _hP3
  obtain ⟨hGL, A, B, hAB⟩ := hres h0 h1 Qstar hQ Ω N hP1 hP2
  exact final233 nu Qstar hQ Ω N hP1 hP2 Gt R1t hGL A B
    (fun χ hU => (hAB χ hU).1) (fun χ hU => (hAB χ hU).2.1)
    (fun χ hU => (hAB χ hU).2.2.1) (fun χ hU => (hAB χ hU).2.2.2)

/-- The literal `hORD` premise of `KWCoreLowerBoundBridges171.minimum_kw_target_of_deep`
(Bridges171.lean:236), from one `Gt`, one `R1t` shared by every `nu`. -/
theorem hORD233 (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hres : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ResidualsAt nu Gt R1t Qstar Ω N) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  fun nu => ordinaryCalculus233 nu Gt R1t (hres nu)

end KWFinal233

#print axioms KWFinal233.final233
#print axioms KWFinal233.ordinaryCalculus233
#print axioms KWFinal233.hORD233
