import ImpCutRegH3FTC773
import Cut443

/-! hORD Route A U3 (IMP-CUTREG-STATEMENTS-773-Lean): the import Props for U4-U6 and their telescope.
`InteriorRegularity4` is inserted verbatim from hord-u2bind-767 U3-STATEMENT.md (sha256 f6ed0409...);
[H3-FTC] is proved in `ImpCutRegH3FTC773`; the [IMP-MW53]-local slot is a Prop parameter of the U5/U6
telescopes (placeholder, no Lean content: see QUOTES.md for its clause table and the named remainder). -/
set_option autoImplicit false
noncomputable section
namespace ImpCutRegStatements773
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- [IMP-EVANS], U2 form (Dyatlov 18.155 Thm 14.23 + Prop 8.12 + Prop 2.3, pinned PDF 9c03576d…b835).
    Interior regularity for locally L2 homogeneous first-order systems with constant elliptic principal
    part on an open subset of R^4. -/
def InteriorRegularity4 : Prop :=
  ∀ (r : ℕ) (U : Set (Fin 4 → ℝ)), IsOpen U →
  ∀ (A : Fin 4 → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)),
    (∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective
      (fun v : EuclideanSpace ℝ (Fin r) => ∑ j : Fin 4, ξ j • A j v)) →
  ∀ (V : (Fin 4 → ℝ) → (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) V U →
  ∀ f : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin r),
    (∀ K : Set (Fin 4 → ℝ), IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K)) →
    (∀ φ : (Fin 4 → ℝ) → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ j : Fin 4, Integrable (fun z => fderiv ℝ φ z (Pi.single j 1) • A j (f z))
        (volume.restrict U)) ∧
      Integrable (fun z => φ z • V z (f z)) (volume.restrict U) ∧
      (∑ j : Fin 4, ∫ z, fderiv ℝ φ z (Pi.single j 1) • A j (f z) ∂(volume.restrict U)) =
        (∫ z, φ z • V z (f z) ∂(volume.restrict U))) →
    ∃ g : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin r),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g U ∧ f =ᵐ[volume.restrict U] g

/-- NEGATIVE CONTROL (not an import): the `⊤` (analytic) variant of [IMP-EVANS], U2 form (Dyatlov 18.155 Thm 14.23 + Prop 8.12 + Prop 2.3, pinned PDF 9c03576d…b835).
    Interior regularity for locally L2 homogeneous first-order systems with constant elliptic principal
    part on an open subset of R^4. -/
def InteriorRegularity4Top : Prop :=
  ∀ (r : ℕ) (U : Set (Fin 4 → ℝ)), IsOpen U →
  ∀ (A : Fin 4 → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)),
    (∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective
      (fun v : EuclideanSpace ℝ (Fin r) => ∑ j : Fin 4, ξ j • A j v)) →
  ∀ (V : (Fin 4 → ℝ) → (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))),
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) V U →
  ∀ f : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin r),
    (∀ K : Set (Fin 4 → ℝ), IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K)) →
    (∀ φ : (Fin 4 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ j : Fin 4, Integrable (fun z => fderiv ℝ φ z (Pi.single j 1) • A j (f z))
        (volume.restrict U)) ∧
      Integrable (fun z => φ z • V z (f z)) (volume.restrict U) ∧
      (∑ j : Fin 4, ∫ z, fderiv ℝ φ z (Pi.single j 1) • A j (f z) ∂(volume.restrict U)) =
        (∫ z, φ z • V z (f z) ∂(volume.restrict U))) →
    ∃ g : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin r),
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) g U ∧ f =ᵐ[volume.restrict U] g

/-- `(∞ : WithTop ℕ∞)` (smooth) is not `⊤` (analytic): the negative control's smoothness token is a
different value, so `InteriorRegularity4Top` is a different (stronger-hypothesis-free, stronger-conclusion)
Prop; no equivalence is claimed. -/
theorem infty_ne_top_withTop : (∞ : WithTop ℕ∞) ≠ ⊤ := WithTop.coe_ne_top

/-- The consumer specialization the U3 note allows: `r := 24`, `U := KWMW272.Slab`. -/
def InteriorRegularity4Slab24 : Prop :=
  ∀ (A : Fin 4 → EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24)),
    (∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective
      (fun v : EuclideanSpace ℝ (Fin 24) => ∑ j : Fin 4, ξ j • A j v)) →
  ∀ (V : (Fin 4 → ℝ) → (EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24))),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) V KWMW272.Slab →
  ∀ f : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 24),
    (∀ K : Set (Fin 4 → ℝ), IsCompact K → K ⊆ KWMW272.Slab → MemLp f 2 (volume.restrict K)) →
    (∀ φ : (Fin 4 → ℝ) → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ KWMW272.Slab →
      (∀ j : Fin 4, Integrable (fun z => fderiv ℝ φ z (Pi.single j 1) • A j (f z))
        (volume.restrict KWMW272.Slab)) ∧
      Integrable (fun z => φ z • V z (f z)) (volume.restrict KWMW272.Slab) ∧
      (∑ j : Fin 4, ∫ z, fderiv ℝ φ z (Pi.single j 1) • A j (f z) ∂(volume.restrict KWMW272.Slab)) =
        (∫ z, φ z • V z (f z) ∂(volume.restrict KWMW272.Slab))) →
    ∃ g : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 24),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g KWMW272.Slab ∧ f =ᵐ[volume.restrict KWMW272.Slab] g

/-- The specialization follows from the general Prop (it is no stronger). -/
theorem interiorRegularity4Slab24_of (h : InteriorRegularity4) : InteriorRegularity4Slab24 :=
  h 24 KWMW272.Slab KWMW272.Slab_open

/-- [H3-FTC] is not an import: it is kernel-proved from the pinned Mathlib. -/
theorem h3ftc : ImpCutRegH3FTC773.H3FTC := ImpCutRegH3FTC773.h3ftc_holds

/-- MW p.44 (PDF): with no j_sigma = 0, the elliptic weights of the linearized KW operator include
(lambda_-, lambda_+) = (-1, 1). This is the weight-range guard of the [IMP-MW53]-local slot. -/
def MWEllipticWeight (lam : ℝ) : Prop := -1 < lam ∧ lam < 1

/-- Guard member (the consumer window) and boundary non-member (`-1` is an indicial root). -/
theorem mwEllipticWeight_window (nu : ℝ) (h0 : 0 < nu) (h1 : nu < 1 / 4) :
    MWEllipticWeight (-1 + nu / 2) ∧ -1 + nu / 2 < -7 / 8 :=
  ⟨⟨by linarith, by linarith⟩, by linarith⟩
theorem not_mwEllipticWeight_neg_one : ¬ MWEllipticWeight (-1) := fun h => lt_irrefl _ h.1
theorem not_mwEllipticWeight_one : ¬ MWEllipticWeight 1 := fun h => lt_irrefl _ h.2

/-- U4 target, R444-b in Lean form (444 REVIEW:36-37): every `u ∈ KsetS1 k (PhysLm0 k) lam`, `lam < 1`,
has smooth periodic lift on `Slab = {0 < y < 4}`. R444-c (InteriorReg) has no Lean object yet. -/
def U4Target : Prop :=
  ∀ (k : ℕ) (lam : ℝ), lam < 1 →
    ∀ u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (KWMW272.lift k u) KWMW272.Slab

/-- U4 telescope: U4 takes only [IMP-EVANS] (U2 form); [H3-FTC] is discharged by `h3ftc`. -/
def U4Telescope : Prop := InteriorRegularity4 → U4Target

/-- U5 telescope (R463-b): the FloorReg conclusion has no Lean object yet (444 STATEMENT.md is written);
the slot `FloorRegLean` is a parameter, the [IMP-MW53]-local slot `IMPMW53Local` is a parameter
(placeholder, no Lean content), and the guard is `MWEllipticWeight`. -/
def U5Telescope (IMPMW53Local : Prop) (FloorRegLean : ℕ → ℝ → Prop) : Prop :=
  InteriorRegularity4 → IMPMW53Local → ∀ (k : ℕ) (lam : ℝ), MWEllipticWeight lam → FloorRegLean k lam

/-- U6 telescope (R444-d + R477-c window, contract 762 §2.3): CutReg on the hORD window. -/
def U6Telescope (IMPMW53Local : Prop) : Prop :=
  InteriorRegularity4 → IMPMW53Local →
    ∀ (k : ℕ) (nu : ℝ), 0 < nu → nu < 1 / 4 → KWCut443.CutReg k (-1 + nu / 2)

/-- The U6 telescope with U4/U5 supplied in between: a join shape U6 must close, taking the two import
slots; it shows the window guard fires (`mwEllipticWeight_window`) so U5's guard is live at the datum. -/
theorem u6_guard_live (nu : ℝ) (h0 : 0 < nu) (h1 : nu < 1 / 4) : MWEllipticWeight (-1 + nu / 2) :=
  (mwEllipticWeight_window nu h0 h1).1

end ImpCutRegStatements773
