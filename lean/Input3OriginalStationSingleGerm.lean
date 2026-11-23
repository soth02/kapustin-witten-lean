import Input3OriginalStationAssembly
import Input3UnconditionalCutReg
open Set KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWCut443 KWL0321
open Input3RemoteFlag (Vanishes flatten flatten_smooth flatten_zero flatten_one)
set_option autoImplicit false
noncomputable section
namespace Input3StationAssembly

/-- Only the weighted local regularity of physical energy solutions on inner patches
remains as input to the literal original all-period station. -/
theorem ordinary_of_local_germ
    (local_reg : ∀ k : ℕ, ∀ ν : ℝ, 0<ν → ν<1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
      ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n+1)⊆Ω n) →
      ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3),
        (∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) → (∀ n, Ω n⊆Q0box k) →
        ∀ n<N, ∀ μ : ℝ, -1+ν/2<μ → μ<1 → ∀ z∈XlamS1 k (-1+ν/2),
          Vanishes k (Ω (n+1)) (PhysLm0 k z) → KWA3HolderSpace.WeightedHolderOn (Ω (n+1)) μ (1/3) (T268 k z)) :
    ∀ ν : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus ν := by
  exact ordinary_of_two_regularity_inputs (fun k ν hν _ => Input3InteriorSmooth.cutReg k (by linarith)) local_reg

end Input3StationAssembly
