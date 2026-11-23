import ImpCutRegStatements773
import HordCutRegAssembly781
import HordU4aAllSlabKernelIdentity807
import OrdinaryHordNoUextJoin769

/-!
# HordRouteAPostU4a814 — Post-U4a Route A Scoping & Repaired U3/U5b Interfaces

Statement-elaboration and discriminator module for job `hord-postu4a-814-b55bc7`
(`ORDINARY-HORD-ROUTEA-POST-U4A-SCOPING-814-Written`), extending contract 778
(`work/parallel-kw/hord-u3iface-778-eac37f/CONTRACT.md`) after:
- accepted `781` (`HordCutRegAssembly781.cutReg_of_floor_interior`),
- accepted `785` (`HordR444CoordinateOperator785.{Lcoord785, M444, B1444, toCoord, ofCoord,
  clifford444, coord444_matches, T268_eq_lift_on_Q0box}`),
- accepted `804` (`HordU4aSeamNull804.seamSet_null`), and
- accepted `807` (`HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero`), which supplies
  785 remaining obligation O1 on all of `KWMW272.Slab`.

It also repairs the `U3a`/`U3b`/`U5b` polyhomogeneous coefficient representation (`PhgCoeffNorm`,
`MWPhgOnIdxNorm`, `MW53LocalAtDatumNorm`, `MW53LocalAtDatum444`) as required by review 778 R1
(`work/parallel-kw-reviews/hord-u3iface-778-eac37f/REVIEW.md:51-52, 80, 82`) to avoid
`OBS-HORD778-U5B-UNNORMALIZED-COEFF-FALSE`, repairs the F3 negative control cutoff (`chiSub1`),
and kernel-checks the discriminator lemmas and `U4b + U4c + U5c -> U6a -> U6b` assembly.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped Classical Topology ContDiff Matrix BigOperators

namespace HordRouteAPostU4a814

open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWCut443
open KWL0321 KWHremLocal363 KWGmZero
open HordCutRegAssembly781 HordR444CoordinateOperator785
open HordU4aAllSlabKernelIdentity807 ImpCutRegStatements773 OrdinaryHordNoUextJoin769

abbrev State := KWA1BackgroundInteraction.State

/-! ## 0. Reconciliation of 785 O1 via Accepted 807 -/

/-- Review 785 O1 (the all-Slab coordinate kernel identity `Lcoord785 M444 B1444 (lift k u) p = 0`
across the tangential torus seam) is literally supplied by accepted 807
`HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero`. -/
theorem u4a_all_slab_supplied (k : ℕ) (lam : ℝ) :
    ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam, ∀ p ∈ Slab,
      Lcoord785 M444 B1444 (lift k u) p = 0 :=
  HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero k lam

/-! ## 1. U3a (`MW-PHG59-DEF-NORM-Lean`): Normalized MW (5.9) Polyhomogeneity -/

/-- Tangential coordinate projection `x = (p 0, p 1, p 2)` on `Point = (Fin 4 → ℝ)`. -/
noncomputable def xpart (p : Point) : Fin 3 → ℝ :=
  fun i => p i.castSucc

/-- Local boundary collar `B_ρ(x_0) × (0, y_0) ⊂ Slab` (for `y_0 ≤ 2 < 4`). -/
def WCollar (x0 : Fin 3 → ℝ) (ρ y0 : ℝ) : Set Point :=
  {p : Point | dist (xpart p) x0 < ρ ∧ 0 < p 3 ∧ p 3 < y0}

lemma wCollar_subset_slab (x0 : Fin 3 → ℝ) (ρ y0 : ℝ) (hy0 : y0 ≤ 2) :
    WCollar x0 ρ y0 ⊆ Slab := by
  intro p hp
  exact ⟨hp.2.1, by linarith [hp.2.2]⟩

/-- One real-form polyhomogeneous summand at exponent `γ ∈ ℂ` and log power `q ∈ ℕ` (C-REAL). -/
noncomputable def phgTerm (γ : ℂ) (q : ℕ)
    (c : (Fin 3 → ℝ) → State × State) (p : Point) : State :=
  ((p 3) ^ γ.re * (Real.log (p 3)) ^ q) •
    (Real.cos (γ.im * Real.log (p 3)) • (c (xpart p)).1 -
     Real.sin (γ.im * Real.log (p 3)) • (c (xpart p)).2)

/-- `b`-weighted iterated derivative bound on a set `W` (C-BDER):
`y^i ‖∂^n g‖ ≤ C y^s (1 + |log y|)^q`, where `i` counts `y`-directions (`HordU3Iface778.lean:16-19`). -/
def BBound (W : Set Point) (s : ℝ) (q : ℕ) (g : Point → State) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Fin 4), ∃ C : ℝ, ∀ p ∈ W,
    (p 3) ^ ((Finset.univ.filter fun m => v m = 3).card) *
      ‖iteratedFDeriv ℝ n g p (fun m => Pi.single (v m) (1 : ℝ))‖ ≤
        C * (p 3) ^ s * (1 + |Real.log (p 3)|) ^ q

/-- Normalized coefficient discipline for MW (5.9) on a collar `WCollar x0 ρ y0`
(resolving review 778 F1/F2 and `OBS-HORD778-U5B-UNNORMALIZED-COEFF-FALSE`):
1. Upper half-plane frequency canonicalization (`0 ≤ γ.im` for `γ ∈ E`), eliminating
   conjugate-pair (`γ` vs `star γ`) cancellation in the real-form sum;
2. Real-exponent sine-slot normalization (`γ.im = 0 → (c γ q x).2 = 0`), eliminating
   the invisible `sin(0) = 0` ghost slot of `ReviewPhg778.ghost_expansion`;
3. Boundary smoothness `ContDiffOn ℝ ∞ (c γ q) {x | dist x x0 < ρ}` (MW p.43:3-4:
   `Ψ_{j,p} ∈ C^∞(∂M)`);
4. Support trimming outside `(E, P)`: `c γ q = 0` whenever `γ ∉ E ∨ P γ < q`;
5. Active leading logarithmic coefficient on `{x | dist x x0 < ρ}` for every `γ ∈ E`:
   `∀ γ ∈ E, ∃ x, dist x x0 < ρ ∧ c γ (P γ) x ≠ 0`. -/
def PhgCoeffNorm (x0 : Fin 3 → ℝ) (ρ : ℝ)
    (E : Set ℂ) (P : ℂ → ℕ)
    (c : ℂ → ℕ → (Fin 3 → ℝ) → State × State) : Prop :=
  (∀ γ ∈ E, 0 ≤ γ.im) ∧
  (∀ γ : ℂ, γ.im = 0 → ∀ q : ℕ, ∀ x : Fin 3 → ℝ, (c γ q x).2 = 0) ∧
  (∀ γ : ℂ, ∀ q : ℕ,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (c γ q) {x : Fin 3 → ℝ | dist x x0 < ρ}) ∧
  (∀ γ : ℂ, ∀ q : ℕ, (γ ∉ E ∨ P γ < q) → c γ q = 0) ∧
  (∀ γ ∈ E, ∃ x : Fin 3 → ℝ, dist x x0 < ρ ∧ c γ (P γ) x ≠ 0)

/-- Indexed normalized polyhomogeneity on `WCollar x0 ρ y0` with explicit `(E, P, c)`:
preserves every clause of `HordU3Iface778.MWPhgOnIdx` (`ContDiffOn ℝ ∞ Ψ`, discrete real-part
finiteness, conormal bound `∃ s, BBound W s 0 Ψ`, and all `b`-derivative remainders `BBound W R ...`)
while strengthening the coefficient hygiene clause to `PhgCoeffNorm x0 ρ E P c`. -/
def MWPhgOnIdxNorm (x0 : Fin 3 → ℝ) (ρ y0 : ℝ) (Ψ : Point → State)
    (E : Set ℂ) (P : ℂ → ℕ)
    (c : ℂ → ℕ → (Fin 3 → ℝ) → State × State) : Prop :=
  ContDiffOn ℝ (∞ : WithTop ℕ∞) Ψ (WCollar x0 ρ y0) ∧
    (∀ R : ℝ, (E ∩ {γ | γ.re < R}).Finite) ∧
    PhgCoeffNorm x0 ρ E P c ∧
    (∃ s : ℝ, BBound (WCollar x0 ρ y0) s 0 Ψ) ∧
    ∀ R : ℝ, BBound (WCollar x0 ρ y0) R (sSup ((fun γ => P γ) '' (E ∩ {γ | γ.re = R})))
      (fun p => Ψ p - ∑ᶠ (γ : ℂ) (_ : γ ∈ E ∧ γ.re < R),
        ∑ q ∈ Finset.range (P γ + 1), phgTerm γ q (c γ q) p)

/-- Existential normalized polyhomogeneity on `WCollar x0 ρ y0`. -/
def MWPhgOnNorm (x0 : Fin 3 → ℝ) (ρ y0 : ℝ) (Ψ : Point → State) : Prop :=
  ∃ (E : Set ℂ) (P : ℂ → ℕ)
    (c : ℂ → ℕ → (Fin 3 → ℝ) → State × State),
    MWPhgOnIdxNorm x0 ρ y0 Ψ E P c

/-- Collar-neighborhood normalized polyhomogeneity near a boundary point `x0`. -/
def MWPhgNearNorm (Ψ : Point → State) (x0 : Fin 3 → ℝ) : Prop :=
  ∃ ρ y0 : ℝ, 0 < ρ ∧ 0 < y0 ∧ MWPhgOnNorm x0 ρ y0 Ψ

/-! ## 2. Repaired F3 Negative Control & Ghost-Exclusion Discriminators -/

/-- Smooth cutoff supported strictly inside `y < 1/2 < 1` (away from the `log y = 0` pole at
`y = 1`), repairing review 778 F3: equal to `1` on `y ≤ 1/4` and `0` on `y ≥ 1/2`. -/
noncomputable def chiSub1 (y : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * y - 1)

/-- Repaired conormal-but-not-polyhomogeneous negative control (MW PDF p.42:46-47:
`y / log y`, cut off by `chiSub1` so it vanishes identically for `y ≥ 1/2`, away from `y = 1`). -/
noncomputable def nonmemberLogInvSub1 (v : State) (p : Point) : State :=
  (chiSub1 (p 3) * (p 3) / Real.log (p 3)) • v

lemma chiSub1_eq_one_of_le {y : ℝ} (hy : y ≤ 1 / 4) : chiSub1 y = 1 := by
  unfold chiSub1
  have h0 : 4 * y - 1 ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero]

lemma chiSub1_eq_zero_of_ge {y : ℝ} (hy : 1 / 2 ≤ y) : chiSub1 y = 0 := by
  unfold chiSub1
  have h1 : (1 : ℝ) ≤ 4 * y - 1 := by linarith
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

lemma nonmemberLogInvSub1_eq_zero_of_ge (v : State) (p : Point) (hp : 1 / 2 ≤ p 3) :
    nonmemberLogInvSub1 v p = 0 := by
  unfold nonmemberLogInvSub1
  rw [chiSub1_eq_zero_of_ge hp, zero_mul, zero_div, zero_smul]

/-- The unnormalized imaginary-slot ghost coefficient table of `ReviewPhg778`:
stores `(0, w)` at `(γ, q) = (0, 0)` where `sin(0 * log y) = 0`. -/
noncomputable def ghostCoeff (w : State) (γ : ℂ) (q : ℕ) : (Fin 3 → ℝ) → State × State :=
  if γ = 0 ∧ q = 0 then fun _ => (0, w) else 0

/-- Kernel-certified discriminator: `PhgCoeffNorm` rejects `ghostCoeff w` for every `w ≠ 0`,
blocking `OBS-HORD778-U5B-UNNORMALIZED-COEFF-FALSE`. -/
theorem not_phgCoeffNorm_ghost (x0 : Fin 3 → ℝ) (ρ : ℝ)
    (E : Set ℂ) (P : ℂ → ℕ) {w : State} (hw : w ≠ 0) :
    ¬ PhgCoeffNorm x0 ρ E P (ghostCoeff w) := by
  intro hNorm
  have h2 := hNorm.2.1 0 Complex.zero_im 0 x0
  simp [ghostCoeff] at h2
  exact hw h2

/-- The zero coefficient table with `E = ∅` satisfies `PhgCoeffNorm`. -/
theorem phgCoeffNorm_empty (x0 : Fin 3 → ℝ) (ρ : ℝ) :
    PhgCoeffNorm x0 ρ (∅ : Set ℂ) (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ; exact False.elim hγ
  · intro _ _ _ _; rfl
  · intro _ _; exact contDiffOn_const
  · intro _ _ _; rfl
  · intro γ hγ; exact False.elim hγ

/-- Under `PhgCoeffNorm` and `0 < y0`, every real active exponent `γ ∈ E` (`γ.im = 0`) produces a
genuinely nonzero effective collar term `phgTerm γ (P γ) (c γ (P γ)) p ≠ 0` at some point
`p ∈ WCollar x0 ρ y0`. -/
theorem effective_term_nonempty_of_phgCoeffNorm
    {x0 : Fin 3 → ℝ} {ρ y0 : ℝ} {E : Set ℂ} {P : ℂ → ℕ}
    {c : ℂ → ℕ → (Fin 3 → ℝ) → State × State}
    (hNorm : PhgCoeffNorm x0 ρ E P c) (hy0 : 0 < y0)
    {γ : ℂ} (hγ : γ ∈ E) (him : γ.im = 0) :
    ∃ p ∈ WCollar x0 ρ y0, phgTerm γ (P γ) (c γ (P γ)) p ≠ 0 := by
  rcases hNorm with ⟨_, hImZero, _, _, hAct⟩
  rcases hAct γ hγ with ⟨x, hx_dist, hx_ne⟩
  have hc2 : (c γ (P γ) x).2 = 0 := hImZero γ him (P γ) x
  have hc1 : (c γ (P γ) x).1 ≠ 0 := by
    intro h1
    apply hx_ne
    exact Prod.ext h1 hc2
  let y : ℝ := min (y0 / 2) (1 / 2)
  have hy_pos : 0 < y := lt_min (half_pos hy0) (by norm_num)
  have hy_lt_y0 : y < y0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hy0)
  have hy_lt_one : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let p : Point := fun i => if h : (i : ℕ) < 3 then x ⟨i, h⟩ else y
  have hxpart : xpart p = x := by
    funext i
    fin_cases i <;> rfl
  have hp3 : p 3 = y := by
    change (if h : ((3 : Fin 4) : ℕ) < 3 then x ⟨3, h⟩ else y) = y
    rw [dif_neg (by decide)]
  refine ⟨p, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [hxpart] using hx_dist
    · simpa [hp3] using hy_pos
    · simpa [hp3] using hy_lt_y0
  · unfold phgTerm
    rw [hxpart, hp3, him, zero_mul, Real.cos_zero, Real.sin_zero, hc2,
      one_smul, zero_smul, sub_zero]
    have hrpow : y ^ γ.re ≠ 0 := (Real.rpow_pos_of_pos hy_pos γ.re).ne'
    have hlog : Real.log y ≠ 0 := (Real.log_neg hy_pos hy_lt_one).ne
    exact smul_ne_zero (mul_ne_zero hrpow (pow_ne_zero (P γ) hlog)) hc1

/-- Under `PhgCoeffNorm`, `0 < y0`, and `∀ γ ∈ E, γ.im = 0`, the three leading-exponent readings
(index-set `∀ γ ∈ E, 1 ≤ γ.re`, stored-coefficient support, and effective-collar-term support)
are equivalent in the Lean kernel. -/
theorem u5b_readings_iff
    {x0 : Fin 3 → ℝ} {ρ y0 : ℝ} {E : Set ℂ} {P : ℂ → ℕ}
    {c : ℂ → ℕ → (Fin 3 → ℝ) → State × State}
    (hNorm : PhgCoeffNorm x0 ρ E P c) (hy0 : 0 < y0)
    (hReal : ∀ γ ∈ E, γ.im = 0) :
    ((∀ γ ∈ E, 1 ≤ γ.re) ↔
      (∀ γ ∈ E, ∀ q ≤ P γ,
        (∃ x : Fin 3 → ℝ, dist x x0 < ρ ∧ c γ q x ≠ 0) → 1 ≤ γ.re)) ∧
    ((∀ γ ∈ E, 1 ≤ γ.re) ↔
      (∀ γ ∈ E, ∀ q ≤ P γ,
        (∃ p ∈ WCollar x0 ρ y0, phgTerm γ q (c γ q) p ≠ 0) → 1 ≤ γ.re)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h1 γ hγ _ _ _
    exact h1 γ hγ
  · intro h2 γ hγ
    exact h2 γ hγ (P γ) le_rfl (hNorm.2.2.2.2 γ hγ)
  · intro h1 γ hγ _ _ _
    exact h1 γ hγ
  · intro h3 γ hγ
    exact h3 γ hγ (P γ) le_rfl
      (effective_term_nonempty_of_phgCoeffNorm hNorm hy0 hγ (hReal γ hγ))

/-! ## 3. U3b (`MW53-LOCAL-DATUM-444-Lean`): Concrete MW 5.3 Datum at `(M444, B1444)` -/

/-- MW weighted `L²`, measure `dx dy` (`43:38-39`): `g ∈ y^{s+1/2} L²` on `W` (`HordU3Iface778.lean:41-42`). -/
def WeightedL2 (s : ℝ) (W : Set Point) (g : Point → State) : Prop :=
  ∫⁻ p in W, ENNReal.ofReal ((p 3) ^ (-2 * s - 1) * ‖g p‖ ^ 2) < ⊤

/-- Indicial root of `L_0 = y L` at `y = 0`: `σ M3 + B1` has a nonzero complex kernel vector `v + i w`
(`HordU3Iface778.lean:45-47`). -/
def IndicialRoot (M3 B1 : State →L[ℝ] State) (σ : ℂ) : Prop :=
  ∃ v w : State, (v ≠ 0 ∨ w ≠ 0) ∧
    σ.re • M3 v + B1 v - σ.im • M3 w = 0 ∧ σ.re • M3 w + B1 w + σ.im • M3 v = 0

/-- LOC-463 smooth cutoff: `1` on `y ≤ 2`, `0` on `y ≥ 5/2` (`HordU3Iface778.lean:49`). -/
noncomputable def chi463 (y : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * y - 4)

/-- Localized MW Proposition 5.3 import schema using the repaired normalized expansion
`MWPhgOnIdxNorm` and the accepted coordinate operator `Lcoord785` (`HordU3Iface778.lean:51-62`). -/
def MW53LocalAtDatumNorm (M : Fin 4 → State →L[ℝ] State) (B1 : State →L[ℝ] State) : Prop :=
  ∀ (k : ℕ) (lam : ℝ), MWEllipticWeight lam →
  ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam,
    let Ψ : Point → State := fun p => chi463 (p 3) • lift k u p
    ContDiffOn ℝ (∞ : WithTop ℕ∞) Ψ Slab →
    WeightedL2 lam (Q0box k) Ψ →
    WeightedL2 (lam - 1) (Q0box k) (Lcoord785 M B1 Ψ) →
    (∀ p ∈ Slab, p 3 < 2 → Lcoord785 M B1 Ψ p = 0) →
    ∀ x0 : Fin 3 → ℝ, ∃ ρ y0 : ℝ, 0 < ρ ∧ 0 < y0 ∧ y0 ≤ 2 ∧
      ∃ (E : Set ℂ) (P : ℂ → ℕ) (c : ℂ → ℕ → (Fin 3 → ℝ) → State × State),
        MWPhgOnIdxNorm x0 ρ y0 Ψ E P c ∧
        ∀ γ ∈ E, ∃ σ : ℂ, ∃ ℓ : ℕ, γ = σ + ℓ ∧ IndicialRoot (M 3) B1 σ

/-- Concrete R444-a instantiation of `MW53LocalAtDatumNorm` at `(M444, B1444)` from accepted 785
(resolving review 778 F4). -/
def MW53LocalAtDatum444 : Prop :=
  MW53LocalAtDatumNorm M444 B1444

/-! ## 4. Remaining Route A Unit Target Propositions (`U3a` through `U6`) -/

/-- `U3a` target bundle: ghost exclusion and equivalence of the three leading-exponent readings
under `PhgCoeffNorm`. -/
def U3aTarget : Prop :=
  (∀ (x0 : Fin 3 → ℝ) (ρ : ℝ) (E : Set ℂ) (P : ℂ → ℕ) (w : State),
    w ≠ 0 → ¬ PhgCoeffNorm x0 ρ E P (ghostCoeff w)) ∧
  (∀ (x0 : Fin 3 → ℝ) (ρ y0 : ℝ) (E : Set ℂ) (P : ℂ → ℕ)
      (c : ℂ → ℕ → (Fin 3 → ℝ) → State × State),
    PhgCoeffNorm x0 ρ E P c → 0 < y0 → (∀ γ ∈ E, γ.im = 0) →
      ((∀ γ ∈ E, 1 ≤ γ.re) ↔
        (∀ γ ∈ E, ∀ q ≤ P γ,
          (∃ x : Fin 3 → ℝ, dist x x0 < ρ ∧ c γ q x ≠ 0) → 1 ≤ γ.re)) ∧
      ((∀ γ ∈ E, 1 ≤ γ.re) ↔
        (∀ γ ∈ E, ∀ q ≤ P γ,
          (∃ p ∈ WCollar x0 ρ y0, phgTerm γ q (c γ q) p ≠ 0) → 1 ≤ γ.re)))

theorem u3a_target_holds : U3aTarget :=
  ⟨fun x0 ρ E P _ hw => not_phgCoeffNorm_ghost x0 ρ E P hw,
   fun _ _ _ _ _ _ hNorm hy0 hReal => u5b_readings_iff hNorm hy0 hReal⟩

/-- `U3b` target: concrete R444-a indicial-root characterization (`R456-b`) at `(M444 3, B1444)`
paired with the concrete `MW53LocalAtDatum444` carrier binding. -/
def U3bTarget : Prop :=
  ∀ σ : ℂ, IndicialRoot (M444 3) B1444 σ ↔ (σ = -1 ∨ σ = 1 ∨ σ = 2)

/-- `U4b` target (`R444B-SMOOTHLIFT-Lean`): literal `ImpCutRegStatements773.U4Telescope`. -/
def U4bTarget : Prop :=
  ImpCutRegStatements773.U4Telescope

/-- `U4c` target (`R444C-INTERIORREG-Lean`): `U4Target` implies `InteriorReg781` of accepted 781. -/
def U4cTarget : Prop :=
  ImpCutRegStatements773.U4Target →
    ∀ (k : ℕ) (lam : ℝ), lam < 1 → HordCutRegAssembly781.InteriorReg781 k lam

/-- `U5a` target (`R463-SOURCEHYP-Lean`): for `Ψ = chi463 (p 3) • lift k u p`, `U4Target` and
accepted 807 `lcoord444_lift_eq_zero` discharge the four local hypotheses of `MW53LocalAtDatum444`
together with `Ψ p = lift k u p` on `p 3 < 2`. -/
def U5aTarget : Prop :=
  ImpCutRegStatements773.U4Target →
    ∀ (k : ℕ) (lam : ℝ),
      MWEllipticWeight lam →
      ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam,
        let Ψ : Point → State := fun p => chi463 (p 3) • lift k u p
        ContDiffOn ℝ (∞ : WithTop ℕ∞) Ψ Slab ∧
        WeightedL2 lam (Q0box k) Ψ ∧
        WeightedL2 (lam - 1) (Q0box k) (Lcoord785 M444 B1444 Ψ) ∧
        (∀ p ∈ Slab, p 3 < 2 → Lcoord785 M444 B1444 Ψ p = 0) ∧
        (∀ p ∈ Slab, p 3 < 2 → Ψ p = lift k u p)

/-- `U5b` target (`R456C-LEADEXP-NORM-Lean`): repaired normalized leading-exponent theorem
(resolving review 778 R1 and `OBS-HORD778-U5B-UNNORMALIZED-COEFF-FALSE`). -/
def U5bTarget : Prop :=
  ∀ (k : ℕ) (lam : ℝ),
    MWEllipticWeight lam →
    ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam,
      ∀ (x0 : Fin 3 → ℝ) (ρ y0 : ℝ),
        0 < ρ → 0 < y0 → y0 ≤ 2 →
        ∀ (E : Set ℂ) (P : ℂ → ℕ)
          (c : ℂ → ℕ → (Fin 3 → ℝ) → State × State),
          MWPhgOnIdxNorm x0 ρ y0 (fun p => chi463 (p 3) • lift k u p) E P c →
          (∀ p ∈ WCollar x0 ρ y0,
            Lcoord785 M444 B1444 (fun q => chi463 (q 3) • lift k u q) p = 0) →
          (∀ γ ∈ E, ∃ σ : ℂ, ∃ ℓ : ℕ,
            γ = σ + ℓ ∧ IndicialRoot (M444 3) B1444 σ) →
          (∀ γ ∈ E, 1 ≤ γ.re ∧ γ.im = 0) ∧
          (∀ γ ∈ E, ∀ q ≤ P γ,
            (∃ x : Fin 3 → ℝ, dist x x0 < ρ ∧ c γ q x ≠ 0) → 1 ≤ γ.re) ∧
          (∀ γ ∈ E, ∀ q ≤ P γ,
            (∃ p ∈ WCollar x0 ρ y0, phgTerm γ q (c γ q) p ≠ 0) → 1 ≤ γ.re)

/-- `U5c` target (`R463-FLOORREG-ASSEMBLY-Lean`): literal `ImpCutRegStatements773.U5Telescope`
instantiated at `MW53LocalAtDatum444` and `HordCutRegAssembly781.FloorReg781`. -/
def U5cTarget : Prop :=
  ImpCutRegStatements773.U5Telescope MW53LocalAtDatum444 HordCutRegAssembly781.FloorReg781

/-- `U6a` target (`R477-CUTREG-JOIN-A-Lean`): literal `ImpCutRegStatements773.U6Telescope`
instantiated at `MW53LocalAtDatum444`. -/
def U6aTarget : Prop :=
  ImpCutRegStatements773.U6Telescope MW53LocalAtDatum444

/-- Residual of `OrdinaryHordNoUextJoin769.hORD_of_zeroProfile_noUEXT` with the `CutReg` conjunct
deleted (`CONTRACT778:322-326`). -/
def HRes0NoUextNoCutReg : Prop :=
  ∀ nu : ℝ, 0 < nu → nu < 1 / 4 →
    ∀ Qstar : Set KWTargetApproximation.BoundaryPoint, IsCompact Qstar →
    ∀ (Om : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Om →
      (∀ n, Om (n + 1) ⊆ Om n) →
    ∀ c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Om n) (Om (n + 1)) (1 / 3),
      (∀ n, CutoffP3 Qstar (c n).chi) →
    ∀ k : ℕ, (∀ n, Om n ⊆ Q0box k) →
      ∃ Gm : MSource k →ₗ[ℝ] MState k,
        KWCut443.MWClause1 k Gm (-1 + nu / 2) ∧
        (∀ chi, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) chi →
          ∀ n < N, ∀ mu : ℝ, -1 + nu / 2 < mu → mu < 1 →
          ∀ f : Source, SupportedInHalfSpace (Om n) f →
            KWA3HolderSpace.WeightedHolderOn (Om n) (mu - 1) (1 / 3) f →
            KWA3HolderSpace.WeightedHolderOn (Om (n + 1)) mu (1 / 3)
              (T268 k (Gm (extS268 k (KWReal196.cutR halfSpace chi f)))))

/-- `U6b` target (`R477-CUTREG-JOIN-B-Lean`): final Route A join removing `CutReg` from the
antecedent of accepted 769 `OrdinaryHordNoUextJoin769.hORD_of_zeroProfile_noUEXT`. -/
def U6bTarget : Prop :=
  InteriorRegularity4 →
    MW53LocalAtDatum444 →
      HRes0NoUextNoCutReg →
      ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu

/-- Kernel-certified assembly of `U6aTarget` from `U4bTarget`, `U4cTarget`, `U5cTarget`, and
accepted `781` (`HordCutRegAssembly781.cutReg_of_floor_interior`). -/
theorem u6a_of_u4b_u4c_u5c
    (hu4b : U4bTarget) (hu4c : U4cTarget) (hu5c : U5cTarget) :
    U6aTarget := by
  intro hIR4 hMW k nu h0 h1
  have hwin : MWEllipticWeight (-1 + nu / 2) :=
    ImpCutRegStatements773.u6_guard_live nu h0 h1
  exact HordCutRegAssembly781.cutReg_of_floor_interior k (-1 + nu / 2)
    (hu5c hIR4 hMW k (-1 + nu / 2) hwin)
    (hu4c (hu4b hIR4) k (-1 + nu / 2) hwin.2)

/-- Kernel-certified assembly of `U6bTarget` from `U6aTarget` and accepted `769`
(`OrdinaryHordNoUextJoin769.hORD_of_zeroProfile_noUEXT`). -/
theorem u6b_of_u6a (hu6a : U6aTarget) : U6bTarget := by
  intro hIR4 hMW hres0
  apply OrdinaryHordNoUextJoin769.hORD_of_zeroProfile_noUEXT
  intro nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
  obtain ⟨Gm, hMW1, hpatch⟩ := hres0 nu h0 h1 Qstar hQ Om N hP1 hP2 c hc k hk
  exact ⟨Gm, hu6a hIR4 hMW k nu h0 h1, hMW1, hpatch⟩

end HordRouteAPostU4a814
