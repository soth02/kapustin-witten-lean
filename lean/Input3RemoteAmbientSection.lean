import Input3FiniteFlagProjection
import Input3RemoteVanishing
import Input3AllPeriodEnergyInverse
open Set KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWL0321 KWCut443
open HordSameMapAlgebra869 Input3Period
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag

/-- The actual image of the original one-sided energy domain at the fixed weight. -/
noncomputable def energyRange (k : ℕ) (lam : ℝ) : Submodule ℝ (MSource k) :=
  (xlamSubmodule k lam).map (PhysLm0 k)

theorem range_iff {k : ℕ} {lam : ℝ} {s : MSource k} :
    s∈energyRange k lam ↔ ∃ z∈XlamS1 k lam, PhysLm0 k z=s := Iff.rfl

/-- A single ambient map, chosen before the source or its weight, preserves the
prescribed energy section on its entire exact physical image. Projected forcings
of all the flag levels retain their open zero neighborhoods. -/
theorem select {k N : ℕ} {lam : ℝ} {Ω : ℕ → Set Point} (hnest : ∀ n, Ω (n+1) ⊆ Ω n)
    {G : MSource k →ₗ[ℝ] MState k} (hG : MWClause1 k G lam) :
    ∃ H : MSource k →ₗ[ℝ] MState k, MWClause1 k H lam ∧ (∀ s, H s∈XlamS1 k lam) ∧
      (∀ s∈energyRange k lam, H s=G s ∧ PhysLm0 k (H s)=s) ∧
      ∀ n<N, ∀ s∈away k (Ω (n+1)), Vanishes k (Ω (n+1)) (PhysLm0 k (H s)) := by
  let Y := energyRange k lam
  obtain ⟨P,fix,ran,pres⟩ := finite_projection Y (fun n => away k (Ω (n+1))) (flags k Ω hnest) N
  let H := G.comp P
  obtain ⟨hE,hR⟩ := (mwClause1_iff_preserve_and_rightInverse k lam G).mp hG
  have read (s : MSource k) : H s∈XlamS1 k lam ∧ PhysLm0 k (H s)=P s := by
    obtain ⟨z,hz,he⟩ := range_iff.mp (ran s)
    change G (P s)∈XlamS1 k lam ∧ PhysLm0 k (G (P s))=P s
    rw [←he];exact ⟨hE z hz,hR z hz⟩
  have ag (s : MSource k) (hs : s∈Y) : H s=G s ∧ PhysLm0 k (H s)=s :=
    ⟨congrArg G (fix s hs),(read s).2.trans (fix s hs)⟩
  refine ⟨H,(mwClause1_iff_preserve_and_rightInverse k lam H).mpr ⟨fun z _ => (read _).1,?_⟩,
    fun s => (read s).1,ag,?_⟩
  · intro z hz
    exact (ag _ (range_iff.mpr ⟨z,hz,rfl⟩)).2
  · intro n hn s hs
    rw [(read s).2];exact pres n hn s hs

/-- The ambient map really exists for each k in the ordinary energy range, and
returns the literal corrected physical representative on every corrected image.
The local zero equation for remote sources is unconditional. -/
theorem remote_equation {k N : ℕ} {lam : ℝ} (hlam : lam≤ -(1/2:ℝ)) {Ω : ℕ → Set Point}
    {Qstar : Set KWTargetApproximation.BoundaryPoint} (hnest : ∀ n, Ω (n+1) ⊆ Ω n)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : ∀ n<N, Ω n⊆Q0box k) :
    ∃ H : MSource k →ₗ[ℝ] MState k, MWClause1 k H lam ∧ (∀ s, H s∈XlamS1 k lam) ∧
      (∀ x : X k, H (IF k (L k x))=IX k x) ∧ (∀ s∈energyRange k lam, PhysLm0 k (H s)=s) ∧
      ∀ n<N, ∀ (χ : Point → ℝ) (f : Source), Vanishes k (Ω (n+1)) (PhysLm0 k
        (H (extS268 k (KWReal196.cutR halfSpace χ (fun p => KWSplit310.remCut
          (fun j x => flatten ((c j).chi x)) n p • f p))))) := by
  obtain ⟨G,hG,_,hg⟩ := energy_inverse k hlam
  obtain ⟨H,hM,hE,agree,hV⟩ := select (N:=N) hnest hG
  refine ⟨H,hM,hE,?_,fun s hs => (agree s hs).2,?_⟩
  · intro x
    exact ((agree _ (range_iff.mpr ⟨IX k x,IX_energy k x hlam,physical_square k x⟩)).1).trans (hg x)
  · intro n hn χ f
    exact hV n hn _ (remote_away c n (hc n) (hb n hn) χ f)

/-- A local homogeneous energy estimate suffices for the exact remote HalfAt.
There is no global physical-preimage assumption for the remote sources. -/
theorem halfAt_of_germ {k N : ℕ} {lam : ℝ} (hlam : lam≤ -(1/2:ℝ)) {Ω : ℕ → Set Point}
    {Qstar : Set KWTargetApproximation.BoundaryPoint} (hnest : ∀ n, Ω (n+1) ⊆ Ω n)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : ∀ n<N, Ω n⊆Q0box k)
    (hloc : ∀ n<N, ∀ μ : ℝ, lam<μ → μ<1 → ∀ z∈XlamS1 k lam,
      Vanishes k (Ω (n+1)) (PhysLm0 k z) →
      KWA3HolderSpace.WeightedHolderOn (Ω (n+1)) μ (1/3) (T268 k z)) :
    ∃ H : MSource k →ₗ[ℝ] MState k, MWClause1 k H lam ∧ (∀ s, H s∈XlamS1 k lam) ∧
      (∀ x : X k, H (IF k (L k x))=IX k x) ∧ (∀ s∈energyRange k lam, PhysLm0 k (H s)=s) ∧
      ∀ χ, KWFinal233.HalfAt lam Ω N (KWHalfB303.Brem k (PhysLm0 k) H χ
        (KWSplit310.remCut (fun j x => flatten ((c j).chi x)))) := by
  obtain ⟨H,hM,hE,hC,hR,hV⟩ := remote_equation hlam hnest c hc hb
  refine ⟨H,hM,hE,hC,hR,?_⟩
  intro χ n hn μ hμ h1 f _ _
  exact hloc n hn μ hμ h1 _ (hE _) (hV n hn χ f)

end Input3RemoteFlag
