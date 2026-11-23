import Input3AllPeriodNearGain
import Input3RemoteAmbientSection
import OrdinaryHordUextMembership766
open Set KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWCut443 KWL0321
open Input3RemoteFlag (Vanishes flatten flatten_smooth flatten_zero flatten_one)
set_option autoImplicit false
noncomputable section
namespace Input3StationAssembly

/-- The complete original leaves at one admissible datum. The near construction,
raw section, correction extension and finite simultaneous selection are proved.
Local regularity is requested only of actual energy fields whose physical sources
vanish in a lifted neighborhood of the indicated inner patch. -/
theorem leaves {k N : ℕ} {ν : ℝ} (hν : 0<ν) (h1 : ν<1/4)
    {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    (hP : KWFinal233.P1 Qstar Ω) (hnest : ∀ n, Ω (n+1)⊆Ω n)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : ∀ n<N, Ω n⊆Q0box k)
    (hreg : CutReg k (-1+ν/2))
    (hloc : ∀ n<N, ∀ μ : ℝ, -1+ν/2<μ → μ<1 → ∀ z∈XlamS1 k (-1+ν/2),
      Vanishes k (Ω (n+1)) (PhysLm0 k z) → KWA3HolderSpace.WeightedHolderOn (Ω (n+1)) μ (1/3) (T268 k z)) :
    ∃ H : MSource k →ₗ[ℝ] MState k, LeavesCut ν Qstar Ω N k H (fun n p => flatten ((c n).chi p)) := by
  obtain ⟨H,hMW,_,_,_,hfar⟩ := Input3RemoteFlag.halfAt_of_germ (by linarith : -1+ν/2≤ -(1/2:ℝ)) hnest c hc hb hloc
  refine ⟨H,hMW,fun n _ w hw => ?_,fun χ hχ => ?_,fun χ _ => hfar χ⟩
  · exact OrdinaryHordUextMembership766.uext_ext268_mem_Xlam k _ _ w (hP n).1 hw
  · exact Input3WeightedDilation.near_gain hν hP hχ c hc flatten flatten_smooth flatten_zero
      (flatten_one (by norm_num)) hb hMW hreg

theorem ordinary_of_two_regularity_inputs
    (kernel : ∀ k : ℕ, ∀ ν : ℝ, 0<ν → ν<1/4 → CutReg k (-1+ν/2))
    (local_reg : ∀ k : ℕ, ∀ ν : ℝ, 0<ν → ν<1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n+1)⊆Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3),
        (∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) → (∀ n, Ω n⊆Q0box k) →
        ∀ n<N, ∀ μ : ℝ, -1+ν/2<μ → μ<1 → ∀ z∈XlamS1 k (-1+ν/2),
          Vanishes k (Ω (n+1)) (PhysLm0 k z) → KWA3HolderSpace.WeightedHolderOn (Ω (n+1)) μ (1/3) (T268 k z)) :
    ∀ ν : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus ν := by
  apply hORD_join_cut_allk flatten
  intro ν hν h1 Qstar hQ Ω N hP hnest c hc k hb
  have hreg := kernel k ν hν h1
  obtain ⟨H,hH⟩ := leaves hν h1 hP hnest c hc (fun n _ => hb n) hreg
    (local_reg k ν hν h1 Qstar hQ Ω N hP hnest c hc hb)
  exact ⟨H,hreg,hH⟩

end Input3StationAssembly
