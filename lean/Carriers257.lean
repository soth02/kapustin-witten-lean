import Model248
/-! Job 257: ORDINARY-MW-CARRIERS-Lean. Concrete MW model carriers on `M = T³ × [0,4]`
(087 ORD_COMPATIBLE_PROJECTIONS.md:12-24; 181 REVIEW.md:20-26; readings [R-SP]/[R-C0] of 162 PROOF.md:9-10):
`MPt := (Fin 3 → AddCircle 1) × Icc 0 4`, carriers `MState := MPt → State`, `MSource := MPt → Value`;
`ext257 u := (u|halfSpace) ∘ chart` (chart = the `Ico 0 1` representative), `T257` = periodic realization
(zero off `0 ≤ y ≤ 4`). `Xlam` = `r^(λ+1/2) H¹₀` as an explicit completion of smooth periodic fields supported
away from both ends (own formulation; pinned Mathlib has no Sobolev space). `Hmu` = `r^μ C₀^(1,γ)` via the
[R-C0] height-scaled bounds on the value and the scaled first derivatives. `Kset Lm` = kernel of the bound
model operator on `Xlam`. `Lm`, `Gm` (the L0 operator and `G~`) remain binders. -/
noncomputable section
open Set Filter MeasureTheory

namespace KWMW257
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- The model manifold `M = T³ × [0,4]`. -/
abbrev MPt : Type := (Fin 3 → AddCircle (1:ℝ)) × Set.Icc (0:ℝ) 4
abbrev MState : Type := MPt → KWA1BackgroundInteraction.State
abbrev MSource : Type := MPt → KWAlignedAugmentedSource.Value

/-- Fundamental-domain chart `M → Point`: tangential `Ico 0 1` representative, height `y`. -/
noncomputable def chart (m : MPt) : Point := fun i =>
  if h : (i : ℕ) < 3 then ((AddCircle.equivIco (1:ℝ) 0 (m.1 ⟨i, h⟩) : ℝ)) else (m.2 : ℝ)

/-- Projection of a slab point to `M` (periodic in `x`). -/
noncomputable def proj (p : Point) (h : p 3 ∈ Icc (0:ℝ) 4) : MPt :=
  (fun j => ((p (Fin.castSucc j) : ℝ) : AddCircle (1:ℝ)), ⟨p 3, h⟩)

/-- The extension `u ↦ (u|halfSpace)^M` on a general value space. -/
noncomputable def extV (V : Type*) [AddCommGroup V] [Module ℝ V] : (Point → V) →ₗ[ℝ] (MPt → V) :=
  (LinearMap.funLeft ℝ V chart).comp (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)))

/-- The periodic realization `M → Point`-fields, zero off the slab `0 ≤ y ≤ 4`. -/
noncomputable def TV (V : Type*) [AddCommGroup V] [Module ℝ V] : (MPt → V) →ₗ[ℝ] (Point → V) where
  toFun v p := if h : p 3 ∈ Icc (0:ℝ) 4 then v (proj p h) else 0
  map_add' v w := by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

noncomputable def ext257 : StateField →ₗ[ℝ] MState := extV KWA1BackgroundInteraction.State
noncomputable def extS257 : Source →ₗ[ℝ] MSource := extV KWAlignedAugmentedSource.Value
noncomputable def T257 : MState →ₗ[ℝ] StateField := TV KWA1BackgroundInteraction.State

/-- The 248 ModelMaps structure on the concrete carriers; `Lm` (L0) and `Gm` (`G~`) are the only binders. -/
noncomputable def D257 (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) :
    KWMW248.ModelMaps MState MSource := ⟨ext257, extS257, T257, Lm, Gm⟩

/-- Boundary defining function `r = min(y, 4-y)` of the two ends (own Lipschitz reading of L0's `r`). -/
noncomputable def rP (p : Point) : ℝ := min (p 3) (4 - p 3)

/-- Open slab `M°` lifted to `Point`. -/
noncomputable def slab : Set Point := {p | 0 < p 3 ∧ p 3 < 4}

/-- Fundamental box of `M°` in `Point`. -/
noncomputable def box : Set Point := {p | (∀ j : Fin 3, 0 ≤ p (Fin.castSucc j) ∧ p (Fin.castSucc j) < 1) ∧ 0 < p 3 ∧ p 3 < 4}

/-- [R-C0] height-scaled `C₀^(0,γ)` bound on the slab with defining function `rP`. -/
noncomputable def C0Bound {E : Type*} [NormedAddCommGroup E] (gamma C : ℝ) (f : Point → E) : Prop :=
  (∀ p ∈ slab, ‖f p‖ ≤ C) ∧
  (∀ p ∈ slab, ∀ q ∈ slab, dist p q ≤ rP p / 2 → ‖f p - f q‖ ≤ C * (dist p q / rP p) ^ gamma)

/-- `H_μ = r^μ C₀^(1,γ)(M)`: the normalized realized field and its scaled first derivatives
`r ∂_i` obey the [R-C0] bounds (087:17, "scaled derivatives"). -/
noncomputable def HmuG (gamma mu : ℝ) : Set MState := {v |
  let F : Point → KWA1BackgroundInteraction.State := fun p => (rP p) ^ (-mu) • T257 v p
  DifferentiableOn ℝ F slab ∧ ∃ C : ℝ, 0 ≤ C ∧ C0Bound gamma C F ∧
    ∀ i : Fin 4, C0Bound gamma C (fun p => rP p • fderiv ℝ F p (Pi.single i 1))}

/-- `H_μ` at `γ = 1/3` (087 fixes γ = 1/3). -/
noncomputable def Hmu (mu : ℝ) : Set MState := HmuG (1/3) mu

/-- Test fields of `H¹₀(M°)`: smooth, `1`-periodic in `x`, vanishing near both ends. -/
noncomputable def TestField (φ : Point → KWA1BackgroundInteraction.State) : Prop :=
  ContDiff ℝ ⊤ φ ∧ (∀ p (j : Fin 3), φ (p + Pi.single (Fin.castSucc j) 1) = φ p) ∧
    ∃ δ > 0, ∀ p, (p 3 < δ ∨ 4 - δ < p 3) → φ p = 0

/-- `X_λ = r^(λ+1/2) H¹₀(M)` (087:12): `r^-(λ+1/2) T u` is an `L²(box)` limit of test fields whose
gradients are `L²(box)`-Cauchy (the completion definition of `H¹₀`). -/
noncomputable def Xlam (lam : ℝ) : Set MState := {u | ∃ φ : ℕ → Point → KWA1BackgroundInteraction.State,
  (∀ n, TestField (φ n)) ∧
  Tendsto (fun n => ∫⁻ p in box, ENNReal.ofReal (‖φ n p - (rP p) ^ (-(lam + 1/2)) • T257 u p‖ ^ 2))
    atTop (nhds 0) ∧
  ∀ ε > (0 : ENNReal), ∃ N, ∀ n ≥ N, ∀ m ≥ N,
    ∫⁻ p in box, ENNReal.ofReal (‖fderiv ℝ (φ n) p - fderiv ℝ (φ m) p‖ ^ 2) < ε}

/-- `K = ker(L : X_λ → Y_λ)` for the bound model operator `Lm`. -/
noncomputable def Kset (Lm : MState →ₗ[ℝ] MSource) (lam : ℝ) : Set MState := {u | u ∈ Xlam lam ∧ Lm u = 0}

/-- 248's four Props on the concrete carriers. -/
noncomputable def MWHyp257 (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) (lam : ℝ) : Prop :=
  KWMW248.MWHyp (D257 Lm Gm) lam (Xlam lam) (Kset Lm lam) Hmu
noncomputable def BProp257 (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) (lam : ℝ) (Ω : ℕ → Set Point)
    (N : ℕ) : Prop :=
  KWMW248.BProp (D257 Lm Gm) lam Ω N (Xlam lam) Hmu
noncomputable def SeamProp257 (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) (lam : ℝ) (Ω : ℕ → Set Point)
    (N : ℕ) : Prop :=
  KWMW248.SeamProp (D257 Lm Gm) lam Ω N
noncomputable def RealizeProp257 (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) : Prop :=
  KWMW248.RealizeProp (D257 Lm Gm)

/-- The embedding `H_μ → WeightedHolderOn (Ω(n+1)) μ (1/3)` named in 248 (BProp clause 2). -/
noncomputable def HmuEmbed (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ x ∈ Hmu mu,
    KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (T257 x)

/-- Named step (C3 target): the bound `R1t` vanishes off the slab `0 ≤ y ≤ 4`. -/
theorem r1t_vanishes_off_slab (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState)
    (u : StateField) (p : Point) (hp : p 3 ∉ Icc (0:ℝ) 4) :
    KWMW248.R1t (D257 Lm Gm) u p = 0 := by
  simp only [KWMW248.R1t, LinearMap.comp_apply, D257, T257, TV, LinearMap.coe_mk, AddHom.coe_mk,
    dif_neg hp]

end KWMW257
