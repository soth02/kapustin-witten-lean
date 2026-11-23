import RGain238

/-! Job 248: ORDINARY-MW-MODEL-MAPS-Lean (typed layer).
MW model maps as named data: state/source model carriers `M`, `MS` (abstract: no Lean MW model space exists),
extension `ext : u ↦ (u|halfSpace)^M`, `extS` on sources, periodic realization `T : M → StateField`, model
operator `Lm` and parametrix `Gm` (= G~). Defined: `R1m := I - Gm ∘ Lm` (= R1~), `R1t := T ∘ R1m ∘ ext`,
`Gt := T ∘ Gm ∘ extS` (211 IC2 shape). 181 (a) is `MWHyp` (range R1~ on X_lam ⊆ K ⊆ H_mu); 181 (b) at
`χ_in = χ_out = 1` is `BProp` ((1·w)^M ∈ X_lam, and T realizes H_mu into `WeightedHolderOn (Ω (n+1)) mu (1/3)`). -/
noncomputable section
open Set

namespace KWMW248
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- The MW model maps (all linear). -/
structure ModelMaps (M MS : Type*) [AddCommGroup M] [Module ℝ M] [AddCommGroup MS] [Module ℝ MS] where
  ext : StateField →ₗ[ℝ] M
  extS : Source →ₗ[ℝ] MS
  T : M →ₗ[ℝ] StateField
  Lm : M →ₗ[ℝ] MS
  Gm : MS →ₗ[ℝ] M

variable {M MS : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup MS] [Module ℝ MS]

/-- `R1~ := I - G~ L`. -/
noncomputable def R1m (D : ModelMaps M MS) : M →ₗ[ℝ] M := LinearMap.id - D.Gm.comp D.Lm

/-- `R1t := T ∘ R1~ ∘ (·)^M`. -/
noncomputable def R1t (D : ModelMaps M MS) : StateField →ₗ[ℝ] StateField := D.T.comp ((R1m D).comp D.ext)

/-- `Gt := T ∘ G~ ∘ (·)^M`. -/
noncomputable def Gt (D : ModelMaps M MS) : Source →ₗ[ℝ] StateField := D.T.comp (D.Gm.comp D.extS)

/-- 181 (a) (MW-HYP smoothing content): `R1~ (X_lam) ⊆ K ⊆ H_mu` for every `lam < mu < 1`. -/
def MWHyp (D : ModelMaps M MS) (lam : ℝ) (Xlam K : Set M) (H : ℝ → Set M) : Prop :=
  (∀ x ∈ Xlam, R1m D x ∈ K) ∧ ∀ mu : ℝ, lam < mu → mu < 1 → K ⊆ H mu

/-- 181 (b) at `χ_in = χ_out = 1`: the extension of domain data lies in `X_lam`, and the realization `T`
maps `H_mu` into `WeightedHolderOn (Ω (n+1)) mu (1/3)`. -/
def BProp (D : ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (Xlam : Set M) (H : ℝ → Set M) : Prop :=
  (∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    D.ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ Xlam) ∧
  (∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ x ∈ H mu,
    KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (D.T x))

/-- Seam for the hGL twin (191 (d) [R-TRANS]): `L` commutes with the extension on domain data. -/
def SeamProp (D : ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
    D.extS (KWReal196.cutR halfSpace (fun _ => (1 : ℝ))
        (KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference w)) =
      D.Lm (D.ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)))

/-- Realization inverts the extension on the half-space. -/
def RealizeProp (D : ModelMaps M MS) : Prop :=
  ∀ u : StateField, ∀ p ∈ halfSpace, D.T (D.ext u) p = u p

end KWMW248
