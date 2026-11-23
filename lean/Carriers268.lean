import Review257
import Review233
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! Job 268: ORDINARY-MW-CARRIERS-Lean repair (after review 257 partial and audit 264).
Carriers indexed by `k : ℕ` (per-datum, 264 D4): tangential half-width `a k = k + 3`, torus period `2 a k`,
so the identity chart on `Q0 k = (-a k, a k)³` is injective (211: `Q0 = (-R-2, R+2)³`, R = k + 1).
`T` = local identity-chart transport, zero outside `Q0 k × (0,4)` (M2). `r` = smooth defining function
(`r = y` on `y ≤ 2`, `r = 4 - y` on `y ≥ 3`, 264 D3) via `Real.smoothTransition`. `Xlam` = finite
`∫ r^(-2λ-1) (|u|² + Σ_V |V u|²)` with `V = r ∂` (264 (b)), smooth-core reading (M1). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical

namespace KWMW268
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- Tangential half-width of the chart cube. -/
noncomputable def a (k : ℕ) : ℝ := (k : ℝ) + 3

theorem a_pos (k : ℕ) : 0 < a k := by unfold a; positivity

theorem a_ge (k : ℕ) : 3 ≤ a k := by unfold a; have := Nat.cast_nonneg (α := ℝ) k; linarith

instance factPer (k : ℕ) : Fact ((0 : ℝ) < 2 * a k) := ⟨by have := a_pos k; linarith⟩

/-- The model manifold `M = T³_(2a) × [0,4]`. -/
abbrev MPt (k : ℕ) : Type := (Fin 3 → AddCircle (2 * a k)) × Set.Icc (0:ℝ) 4
abbrev MState (k : ℕ) : Type := MPt k → KWA1BackgroundInteraction.State
abbrev MSource (k : ℕ) : Type := MPt k → KWAlignedAugmentedSource.Value

/-- Identity chart `M → Point`: tangential `Ico (-a) a` representative, height `y`. -/
noncomputable def chart (k : ℕ) (m : MPt k) : Point := fun i =>
  if h : (i : ℕ) < 3 then ((AddCircle.equivIco (2 * a k) (-a k) (m.1 ⟨i, h⟩) : ℝ)) else (m.2 : ℝ)

/-- The chart cube `Q0 × (0,4)` in `Point`. -/
def Q0box (k : ℕ) : Set Point :=
  {p | (∀ j : Fin 3, -a k < p (Fin.castSucc j) ∧ p (Fin.castSucc j) < a k) ∧ 0 < p 3 ∧ p 3 < 4}

theorem Q0box_y {k : ℕ} {p : Point} (h : p ∈ Q0box k) : p 3 ∈ Icc (0:ℝ) 4 := ⟨h.2.1.le, h.2.2.le⟩

noncomputable def proj (k : ℕ) (p : Point) (h : p 3 ∈ Icc (0:ℝ) 4) : MPt k :=
  (fun j => ((p (Fin.castSucc j) : ℝ) : AddCircle (2 * a k)), ⟨p 3, h⟩)

/-- Extension `u ↦ (u|halfSpace)^M` (257's `extV` shape, new chart). -/
noncomputable def extV (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] : (Point → V) →ₗ[ℝ] (MPt k → V) :=
  (LinearMap.funLeft ℝ V (chart k)).comp (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)))

/-- Local realization (211): identity chart on `Q0 × (0,4)`, zero outside. -/
noncomputable def TV (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] : (MPt k → V) →ₗ[ℝ] (Point → V) where
  toFun v p := if h : p ∈ Q0box k then v (proj k p (Q0box_y h)) else 0
  map_add' v w := by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem TV_off (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] (v : MPt k → V) {p : Point}
    (hp : p ∉ Q0box k) : TV k V v p = 0 := by
  simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hp]

noncomputable def ext268 (k : ℕ) : StateField →ₗ[ℝ] MState k := extV k KWA1BackgroundInteraction.State
noncomputable def extS268 (k : ℕ) : Source →ₗ[ℝ] MSource k := extV k KWAlignedAugmentedSource.Value
noncomputable def T268 (k : ℕ) : MState k →ₗ[ℝ] StateField := TV k KWA1BackgroundInteraction.State

/-- The 248 ModelMaps structure on the concrete carriers; `Lm` (L0) and `Gm` (G~) stay binders. -/
noncomputable def D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) :
    KWMW248.ModelMaps (MState k) (MSource k) := ⟨ext268 k, extS268 k, T268 k, Lm, Gm⟩

/-- 149's smooth boundary defining function (264 D3). -/
noncomputable def rS (y : ℝ) : ℝ :=
  (1 - Real.smoothTransition (y - 2)) * y + Real.smoothTransition (y - 2) * (4 - y)

theorem rS_lo {y : ℝ} (hy : y ≤ 2) : rS y = y := by
  simp [rS, Real.smoothTransition.zero_of_nonpos (by linarith : y - 2 ≤ 0)]

theorem rS_hi {y : ℝ} (hy : 3 ≤ y) : rS y = 4 - y := by
  simp [rS, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - 2)]

theorem rS_pos {y : ℝ} (h0 : 0 < y) (h4 : y < 4) : 0 < rS y := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS
  rcases eq_or_lt_of_le s1 with h | h
  · rw [h]; linarith
  · have : 0 < (1 - Real.smoothTransition (y - 2)) * y := mul_pos (by linarith) h0
    have : 0 ≤ Real.smoothTransition (y - 2) * (4 - y) := mul_nonneg s0 (by linarith)
    linarith

theorem rS_contDiff {n : ℕ∞} : ContDiff ℝ n rS := by
  unfold rS
  have hs : ContDiff ℝ n (fun y : ℝ => Real.smoothTransition (y - 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.sub hs).mul contDiff_id).add (hs.mul (contDiff_const.sub contDiff_id))

/-- Scaled first-jet square: value plus the `V₀ = span{r ∂_y, r ∂_{x_i}}` derivatives (264 (a)). -/
noncomputable def scaledJet (f : Point → KWA1BackgroundInteraction.State) (p : Point) : ℝ :=
  ‖f p‖ ^ 2 + ∑ axis : Fin 4, ‖rS (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2

/-- `r^(-2λ-1) × scaled jet` (the `ordinaryWeightedDensity` shape with `y ↦ r`). -/
noncomputable def weightedDensity (lam : ℝ) (f : Point → KWA1BackgroundInteraction.State) (p : Point) : ℝ :=
  rS (p 3) ^ (-2 * lam - 1) * scaledJet f p

/-- `X_λ` (264 (b)), smooth-core reading: realized field differentiable on the chart cube with finite
weighted scaled integral. -/
noncomputable def Xlam (k : ℕ) (lam : ℝ) : Set (MState k) := {u |
  DifferentiableOn ℝ (T268 k u) (Q0box k) ∧
    ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k u) p) < ⊤}

/-- [R-C0] height-scaled bound with the smooth `r` on the chart cube. -/
noncomputable def C0Bound {E : Type*} [NormedAddCommGroup E] (k : ℕ) (gamma C : ℝ) (f : Point → E) : Prop :=
  (∀ p ∈ Q0box k, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Q0box k, ∀ q ∈ Q0box k, dist p q ≤ rS (p 3) / 2 → ‖f p - f q‖ ≤ C * (dist p q / rS (p 3)) ^ gamma)

/-- `H_μ = r^μ C₀^(1,γ)(M)` (257's reading, local `T`, smooth `r`). -/
noncomputable def HmuG (k : ℕ) (gamma mu : ℝ) : Set (MState k) := {v |
  let F : Point → KWA1BackgroundInteraction.State := fun p => (rS (p 3)) ^ (-mu) • T268 k v p
  DifferentiableOn ℝ F (Q0box k) ∧ ∃ C : ℝ, 0 ≤ C ∧ C0Bound k gamma C F ∧
    ∀ i : Fin 4, C0Bound k gamma C (fun p => rS (p 3) • fderiv ℝ F p (Pi.single i 1))}

noncomputable def Hmu (k : ℕ) (mu : ℝ) : Set (MState k) := HmuG k (1/3) mu

/-- `K = ker(L : X_λ → Y_λ)` for the bound model operator `Lm`. -/
noncomputable def Kset (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Set (MState k) :=
  {u | u ∈ Xlam k lam ∧ Lm u = 0}

/-- 264 (b): `H_μ ↪ X_λ` for `μ > λ` — stated, not proved here (named Prop). -/
def HmuEmbedX (k : ℕ) (lam : ℝ) : Prop := ∀ mu : ℝ, lam < mu → mu < 1 → Hmu k mu ⊆ Xlam k lam

/-- 248's four Props on the concrete carriers. -/
noncomputable def MWHyp268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) : Prop :=
  KWMW248.MWHyp (D268 k Lm Gm) lam (Xlam k lam) (Kset k Lm lam) (Hmu k)
noncomputable def BProp268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  KWMW248.BProp (D268 k Lm Gm) lam Ω N (Xlam k lam) (Hmu k)
noncomputable def SeamProp268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  KWMW248.SeamProp (D268 k Lm Gm) lam Ω N
noncomputable def RealizeProp268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) : Prop :=
  KWMW248.RealizeProp (D268 k Lm Gm)

/-- M4: per-datum carrier residuals (264 D4): for each datum a chart size `k` and model maps. -/
def CarrierResiduals : Prop :=
  ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
    IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∃ (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k),
        KWFinal233.ResidualsAt nu (KWMW248.Gt (D268 k Lm Gm)) (KWMW248.R1t (D268 k Lm Gm)) Qstar Ω N

/-- M4: per-datum carriers feed hORD through `hORD_dep` (Review233.lean:83). -/
theorem hORD_of_carriers (h : CarrierResiduals) : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWReview233.hORD_dep (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Lm, Gm, hr⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
    exact ⟨_, _, hr⟩)

/-- Named step (C3 target): the bound `R1t` vanishes at heights `y ≥ 4`. -/
theorem r1t_vanishes_above (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (u : StateField) (p : Point) (hp : 4 ≤ p 3) : KWMW248.R1t (D268 k Lm Gm) u p = 0 := by
  have : p ∉ Q0box k := fun h => by linarith [h.2.2]
  simp only [KWMW248.R1t, LinearMap.comp_apply, D268, T268]
  exact TV_off k _ this

/-- A height-5 point. -/
noncomputable def p5 : Point := fun i => if i = 3 then 5 else 0

theorem p5_3 : p5 3 = 5 := by simp [p5]

/-- C1 (compiled negation of `r1t_universal`): the identity is not `R1t D` for any bound `D`. -/
theorem c1_not_universal (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) :
    (LinearMap.id : StateField →ₗ[ℝ] StateField) ≠ KWMW248.R1t (D268 k Lm Gm) := by
  intro h
  obtain ⟨s, hs⟩ := exists_ne (0 : KWA1BackgroundInteraction.State)
  have e := congrArg (fun F : StateField →ₗ[ℝ] StateField => F (fun _ => s) p5) h
  simp only [LinearMap.id_apply] at e
  rw [r1t_vanishes_above k Lm Gm _ p5 (by rw [p5_3]; norm_num)] at e
  exact hs e

/-- C5a: the local realization is not `x₀`-periodic (the step `T257_periodic` of
`gl257_forces_periodic` fails for `T268`). -/
noncomputable def pedge (k : ℕ) : Point := fun i => if i = 0 then a k - 1/2 else if i = 3 then 1 else 0

theorem c5a_not_periodic (k : ℕ) : ∃ (v : MState k) (p : Point), p ∈ halfSpace ∧
    T268 k v (KWMW257Review.sh p) ≠ T268 k v p := by
  obtain ⟨s, hs⟩ := exists_ne (0 : KWA1BackgroundInteraction.State)
  have ha := a_ge k
  refine ⟨fun _ => s, pedge k, by show (0:ℝ) < pedge k 3; simp [pedge], ?_⟩
  have hin : pedge k ∈ Q0box k := by
    refine ⟨fun j => ?_, by simp [pedge], by simp [pedge]⟩
    fin_cases j <;> simp [pedge] <;> first | (norm_num; linarith) | linarith | (constructor <;> linarith)
  have hout : KWMW257Review.sh (pedge k) ∉ Q0box k := by
    intro h
    have := (h.1 0).2
    simp [KWMW257Review.sh, KWMW257Review.e0, pedge] at this
    linarith
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hin, dif_neg hout]
  exact fun e => hs e.symm

end KWMW268

namespace KWMW268Mutant
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

/-- C3 mutant: `M` with the height boundedness dropped (`y ∈ [0,∞)`, box without `y < 4`). -/
abbrev MPtU (k : ℕ) : Type := (Fin 3 → AddCircle (2 * a k)) × Set.Ici (0:ℝ)
def QboxU (k : ℕ) : Set Point :=
  {p | (∀ j : Fin 3, -a k < p (Fin.castSucc j) ∧ p (Fin.castSucc j) < a k) ∧ 0 < p 3}
noncomputable def chartU (k : ℕ) (m : MPtU k) : Point := fun i =>
  if h : (i : ℕ) < 3 then ((AddCircle.equivIco (2 * a k) (-a k) (m.1 ⟨i, h⟩) : ℝ)) else (m.2 : ℝ)
noncomputable def projU (k : ℕ) (p : Point) (h : p ∈ QboxU k) : MPtU k :=
  (fun j => ((p (Fin.castSucc j) : ℝ) : AddCircle (2 * a k)), ⟨p 3, le_of_lt h.2⟩)
noncomputable def TU (k : ℕ) : (MPtU k → KWA1BackgroundInteraction.State) →ₗ[ℝ] StateField where
  toFun v p := if h : p ∈ QboxU k then v (projU k p h) else 0
  map_add' v w := by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
noncomputable def extU (k : ℕ) : StateField →ₗ[ℝ] (MPtU k → KWA1BackgroundInteraction.State) :=
  (LinearMap.funLeft ℝ _ (chartU k)).comp (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)))

/-- C3 (compiled negation of `r1t_vanishes_above` for the unbounded mutant, `Lm = Gm = 0`). -/
theorem c3_unbounded_breaks (k : ℕ) : ∃ (u : StateField) (p : Point), 4 ≤ p 3 ∧
    (TU k).comp (extU k) u p ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_ne (0 : KWA1BackgroundInteraction.State)
  have ha := a_pos k
  refine ⟨fun _ => s, p5, by rw [p5_3]; norm_num, ?_⟩
  have hin : p5 ∈ QboxU k := by
    refine ⟨fun j => ?_, by rw [p5_3]; norm_num⟩
    fin_cases j <;> simp [p5] <;> linarith
  have hc : chartU k (projU k p5 hin) 3 = 5 := by
    unfold chartU; rw [dif_neg (by decide)]; simp [projU, p5]
  have hh : chartU k (projU k p5 hin) ∈ halfSpace := by show (0:ℝ) < _; rw [hc]; norm_num
  show (if h : p5 ∈ QboxU k then (extU k (fun _ => s)) (projU k p5 h) else 0) ≠ 0
  rw [dif_pos hin]
  show (KWReal196.cutR halfSpace (fun _ => (1:ℝ)) (fun _ => s)) (chartU k (projU k p5 hin)) ≠ 0
  simp only [KWReal196.cutR, LinearMap.coe_mk, AddHom.coe_mk, if_pos hh, one_smul]
  exact hs

end KWMW268Mutant

namespace KWMW268C4
/-- C4 (computed row, 264 exponent table): `u = y^μ ∈ H_μ` near `y = 0` at `(λ, μ) = (-1/2, 1/2)`.
Weighted exponent of the `p = 0` term and of the scaled `p = 1` term: `2μ - 2λ - 1`; unscaled `p = 1`: `2μ - 2λ - 3`. -/
noncomputable def lam0 : ℝ := -1/2
noncomputable def mu0 : ℝ := 1/2
theorem row_scaled : 2 * mu0 - 2 * lam0 - 1 = 1 := by norm_num [mu0, lam0]
theorem row_unscaled : 2 * mu0 - 2 * lam0 - 3 = -1 := by norm_num [mu0, lam0]
/-- Scaled rows (p = 0 and p = 1): integrable on `(0,1)`. -/
theorem c4_scaled_ok : IntervalIntegrable (fun y : ℝ => y ^ (2 * mu0 - 2 * lam0 - 1)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by rw [row_scaled]; norm_num)
/-- Unscaled mutant row (p = 1): not integrable, so `hmu_embed` fails for the unscaled `X_λ` at `μ > λ`. -/
theorem c4_unscaled_fails : ¬ IntervalIntegrable (fun y : ℝ => y ^ (2 * mu0 - 2 * lam0 - 3)) volume 0 1 := by
  rw [row_unscaled]
  have : (fun y : ℝ => y ^ (-1 : ℝ)) = fun y => y⁻¹ := funext fun y => Real.rpow_neg_one y
  rw [this, intervalIntegrable_inv_iff]
  simp
end KWMW268C4

#print axioms KWMW268.rS_contDiff
#print axioms KWMW268.rS_pos
#print axioms KWMW268.hORD_of_carriers
#print axioms KWMW268.r1t_vanishes_above
#print axioms KWMW268.c1_not_universal
#print axioms KWMW268.c5a_not_periodic
#print axioms KWMW268Mutant.c3_unbounded_breaks
#print axioms KWMW268C4.c4_scaled_ok
#print axioms KWMW268C4.c4_unscaled_fails
