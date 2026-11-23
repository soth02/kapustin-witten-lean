import A3OrdinaryIteration
import ReviewSeam188

/-!
# Job 196: REAL-Lean, typed layer (Lean twin of accepted written 191)

Abstract layer: carriers `X` (points), `V` (source values), `W` (state values), a set `H`
(half-space), a cutoff `χ`, and abstract linear `Gt`, `R1t`.  With the restriction
`cutR H χ f := 1_H · (χ f)` and multiplication `mulR χ`, set
  green     := mulR χ ∘ Gt  ∘ cutR H χ      (191: χ_out·T(G̃((χ_in·f)|halfSpace)))
  remainder := mulR χ ∘ R1t ∘ cutR H χ      (191: χ_out·T(R1̃((χ_in·u)|halfSpace)))
KW layer: `X = Point`, `H = halfSpace`, `χ` from `KWUry188.statementU_L9REAL`.
The transport T and the choice-based section s of 191 are not formalized: they are
absorbed into the abstract `Gt`, `R1t` and the named hypothesis `hGL`.
-/

noncomputable section
open Set Filter Topology

namespace KWReal196

section Abstract
variable {X V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

open Classical in
/-- `f ↦ 1_H · (χ f)`: restriction to `H` after the inner cutoff. -/
noncomputable def cutR (H : Set X) (χ : X → ℝ) : (X → V) →ₗ[ℝ] (X → V) where
  toFun f p := if p ∈ H then χ p • f p else 0
  map_add' f g := by
    funext p; by_cases hp : p ∈ H <;> simp [hp, smul_add]
  map_smul' c f := by
    funext p; by_cases hp : p ∈ H <;> simp [hp, smul_comm c]

/-- `u ↦ χ u`: the outer cutoff. -/
noncomputable def mulR (χ : X → ℝ) : (X → W) →ₗ[ℝ] (X → W) where
  toFun u p := χ p • u p
  map_add' f g := by funext p; simp [smul_add]
  map_smul' c f := by funext p; simp [smul_comm c]

noncomputable def green (H : Set X) (χ : X → ℝ) (Gt : (X → V) →ₗ[ℝ] (X → W)) :
    (X → V) →ₗ[ℝ] (X → W) :=
  (mulR χ).comp (Gt.comp (cutR H χ))

noncomputable def remainder (H : Set X) (χ : X → ℝ) (R1t : (X → W) →ₗ[ℝ] (X → W)) :
    (X → W) →ₗ[ℝ] (X → W) :=
  (mulR χ).comp (R1t.comp (cutR H χ))

theorem cutR_apply (H : Set X) (χ : X → ℝ) (f : X → V) (p : X) (hp : p ∈ H) :
    cutR H χ f p = χ p • f p := by
  classical
  simp [cutR, hp]

theorem cutR_congr (H : Set X) (χ : X → ℝ) (f g : X → V) (h : EqOn f g H) :
    cutR H χ f = cutR H χ g := by
  classical
  funext p; by_cases hp : p ∈ H
  · simp [cutR, hp, h hp]
  · simp [cutR, hp]

/-- FOC:21 at the typed layer (no hypothesis on `Gt`). -/
theorem respects_abs (H : Set X) (χ : X → ℝ) (Gt : (X → V) →ₗ[ℝ] (X → W)) :
    ∀ f g : X → V, EqOn f g H → EqOn (green H χ Gt f) (green H χ Gt g) H := by
  intro f g h p _
  simp only [green, LinearMap.comp_apply, cutR_congr H χ f g h]

/-- `χ = 1` wherever the data can be nonzero lets the cutoff be replaced by `1`. -/
theorem cutR_one_of {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (H : Set X) (χ : X → ℝ)
    (f : X → Y) (h : ∀ p ∈ H, χ p ≠ 1 → f p = 0) :
    cutR H χ f = cutR H (fun _ => (1 : ℝ)) f := by
  classical
  funext p; by_cases hp : p ∈ H
  · by_cases hχ : χ p = 1
    · simp [cutR, hp, hχ]
    · simp [cutR, hp, h p hp hχ]
  · simp [cutR, hp]

/-- FOC:22-24 at the typed layer. -/
theorem left_identity_abs {C : Type*} (H : Set X) (χ : X → ℝ)
    (Gt : (X → V) →ₗ[ℝ] (X → W)) (R1t : (X → W) →ₗ[ℝ] (X → W))
    (L : C → X → V) (val : C → X → W) (Adm : C → Prop)
    (hGL : ∀ w, Adm w → EqOn (Gt (cutR H (fun _ => (1 : ℝ)) (L w)))
      (fun p => val w p - R1t (cutR H (fun _ => (1 : ℝ)) (val w)) p) H)
    (hone : ∀ w, Adm w → ∀ p ∈ H, χ p ≠ 1 → L w p = 0 ∧ val w p = 0) :
    ∀ w, Adm w → EqOn (green H χ Gt (L w)) (fun p => val w p - remainder H χ R1t (val w) p) H := by
  intro w hw p hp
  have e1 := cutR_one_of H χ (L w) (fun q hq hχ => (hone w hw q hq hχ).1)
  have e2 := cutR_one_of H χ (val w) (fun q hq hχ => (hone w hw q hq hχ).2)
  have hv : χ p • val w p = val w p := by
    by_cases hχ : χ p = 1
    · simp [hχ]
    · simp [(hone w hw p hp hχ).2]
  simp only [green, remainder, LinearMap.comp_apply, mulR, LinearMap.coe_mk, AddHom.coe_mk]
  rw [e1, e2, hGL w hw hp, smul_sub, hv]

end Abstract

section KW
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- The KW instance: `χ` from `KWUry188.statementU_L9REAL`, `H = halfSpace`, the three
FOC clauses (linearity is the `→ₗ[ℝ]` type) for every `n < N`. -/
theorem real196 (Qstar U : Set (Fin 3 → ℝ)) (hQ : IsCompact Qstar) (hUo : IsOpen U) (hQU : Qstar ⊆ U)
    (R : Correction) (lam : ℝ) (patch : ℕ → Set Point) (N : ℕ)
    (hpatch : ∀ n < N, ∀ p ∈ patch n,
      KWTargetApproximation.boundaryPoint p ∈ Qstar ∧ p 3 ∈ Icc (0 : ℝ) 1)
    (hopen : ∀ n < N, IsOpen (halfSpace \ patch n))
    (hLoc : ∀ (w : Correction) (p : Point), (∀ᶠ q in 𝓝 p, correctionValue w q = 0) →
      KWA1Operator.physicalLinear R w p = 0)
    (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hGL : ∀ n < N, ∀ w : Correction, OrdinaryDomainData (patch n) lam w →
      EqOn (Gt (cutR halfSpace (fun _ => (1 : ℝ)) (KWA1Operator.physicalLinear R w)))
        (fun p => correctionValue w p - R1t (cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) p)
        halfSpace) :
    ∃ χ : Point → ℝ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout U) χ ∧
      (∀ f g : Source, EqOn f g halfSpace →
        EqOn (green halfSpace χ Gt f) (green halfSpace χ Gt g) halfSpace) ∧
      (∀ n < N, ∀ w : Correction, OrdinaryDomainData (patch n) lam w →
        EqOn (green halfSpace χ Gt (KWA1Operator.physicalLinear R w))
          (fun p => correctionValue w p - remainder halfSpace χ R1t (correctionValue w) p) halfSpace) := by
  obtain ⟨χ, hU⟩ := KWUry188.statementU_L9REAL Qstar U hQ hUo hQU
  obtain ⟨Wset, _, hKW, hχW⟩ := hU.U2_one_near
  refine ⟨χ, hU, respects_abs halfSpace χ Gt, ?_⟩
  intro n hn
  refine left_identity_abs halfSpace χ Gt R1t (KWA1Operator.physicalLinear R) correctionValue
    (OrdinaryDomainData (patch n) lam) (hGL n hn) ?_
  intro w hw p hp hχ
  have hpn : p ∉ patch n := by
    intro hpn
    have hK : p ∈ KWUry188.Kin Qstar := by
      rw [KWUry188Review.seam_Kin]; exact hpatch n hn p hpn
    exact hχ (hχW (hKW hK))
  have hsupp := hw.2.1
  refine ⟨hLoc w p ?_, hsupp p hp hpn⟩
  exact Filter.eventually_of_mem ((hopen n hn).mem_nhds ⟨hp, hpn⟩) (fun q hq => hsupp q hq.1 hq.2)

/-- Packaging: with the remaining FOC clauses (heights, nesting, `gamma`, `gain`,
`remainder_gain`) supplied as hypotheses on these very maps, the exact pinned
`FixedOrdinaryCalculus` object is built with `green`/`remainder` above. -/
def foc196 (R : Correction) (lam gam : ℝ) (patch : ℕ → Set Point) (N : ℕ) (χ : Point → ℝ)
    (Gt : Source →ₗ[ℝ] StateField) (R1t : StateField →ₗ[ℝ] StateField)
    (hg0 : 0 < gam) (hg1 : gam ≤ 1) (hh : ∀ n ≤ N, KWA3HolderSpace.HeightPatch (patch n))
    (hnest : ∀ n < N, patch (n+1) ⊆ patch n)
    (hleft : ∀ n < N, ∀ w : Correction, OrdinaryDomainData (patch n) lam w →
        EqOn (green halfSpace χ Gt (KWA1Operator.physicalLinear R w))
          (fun p => correctionValue w p - remainder halfSpace χ R1t (correctionValue w) p) halfSpace)
    (hgain : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ f : Source,
      SupportedInHalfSpace (patch n) f → KWA3HolderSpace.WeightedHolderOn (patch n) (mu-1) gam f →
        KWA3HolderSpace.WeightedHolderOn (patch (n+1)) mu gam (green halfSpace χ Gt f))
    (hrgain : ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ w : Correction,
      OrdinaryDomainData (patch n) lam w →
        KWA3HolderSpace.WeightedHolderOn (patch (n+1)) mu gam
          (remainder halfSpace χ R1t (correctionValue w))) :
    KWA3OrdinaryIteration.FixedOrdinaryCalculus R lam gam patch N where
  green := green halfSpace χ Gt
  remainder := remainder halfSpace χ R1t
  gamma_pos := hg0
  gamma_le_one := hg1
  height := hh
  nested := hnest
  respects_halfSpace := respects_abs halfSpace χ Gt
  left_identity := hleft
  gain := hgain
  remainder_gain := hrgain

end KW
end KWReal196
