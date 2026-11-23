import HordLiteralWeakSystem846
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
noncomputable section
open scoped ContDiff

namespace HordSmoothLiftClosure852

open MeasureTheory Set HordRouteAU4b1aSymbolTransport826

/-!
# HordSmoothLiftClosure852 (`ORDINARY-HORD-ROUTEA-U4B3-SMOOTH-LIFT-CLOSURE-852-Lean`)

Lean 4.19.0 formalization of the conditional smooth-lift closure `U4Telescope`:
assuming `ImpCutRegStatements773.InteriorRegularity4`, for every `k : ℕ`, `lam < 1`, and
`u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam`, the original periodic lift
`KWMW272.lift k u` satisfies `ContDiffOn ℝ (∞ : WithTop ℕ∞) (KWMW272.lift k u) KWMW272.Slab`.

The proof decomposes into the two planned obligations:
1. **Node `weak-representative` (`exists_smooth_ae_rep_e24_lift`):**
   Applies `ImpCutRegStatements773.interiorRegularity4Slab24_of hIR4` to the accepted
   symbol/potential pair `(A24, V24)` from `826`, the compact-local `L²` antecedent from `843`,
   and the literal weak-system theorem `HordLiteralWeakSystem846.literal_weak_system` from `846`
   at the same field `f = fun z => e24 (KWMW272.lift k u z)` on `KWMW272.Slab`.
2. **Node `pointwise-transfer` (`eqOn_e24_of_ae_eq_on_open`,
   `contDiffOn_of_smooth_ae_rep_e24_on_open`, `contDiffOn_lift_of_smooth_ae_rep`):**
   Upgrades the almost-everywhere equality `(fun z => e24 (F z)) =ᵐ[volume.restrict U] g`
   on an open set `U ⊆ ℝ⁴` to pointwise equality `Set.EqOn` via
   `MeasureTheory.Measure.eqOn_open_of_ae_eq` (using `hu.1.1.continuousOn` for `F = KWMW272.lift k u`
   on `U = KWMW272.Slab`), transfers `ContDiffOn ℝ (∞ : WithTop ℕ∞)` from `g` to `e24 ∘ F`, and
   transports back to `F` through the smooth continuous linear equivalence `e24.symm`.
-/

/-- **Node `weak-representative`:**
Applying `ImpCutRegStatements773.interiorRegularity4Slab24_of hIR4` to the accepted `826`, `843`,
and `846` suppliers produces a smooth representative `g` on `KWMW272.Slab` that agrees almost
everywhere with `fun z => e24 (KWMW272.lift k u z)` on `volume.restrict KWMW272.Slab`. -/
theorem exists_smooth_ae_rep_e24_lift
    (hIR4 : ImpCutRegStatements773.InteriorRegularity4)
    (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam) :
    ∃ g : (Fin 4 → ℝ) → E24,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g KWMW272.Slab ∧
      (fun z => e24 (KWMW272.lift k u z)) =ᵐ[volume.restrict KWMW272.Slab] g :=
  ImpCutRegStatements773.interiorRegularity4Slab24_of hIR4
    A24
    a24_symbol_bijective
    V24
    v24_contDiffOn
    (fun z => e24 (KWMW272.lift k u z))
    (HordCompactLocalIntegrability843.corollary_4_2_same_f_antecedents k lam hlam u hu).1
    (HordLiteralWeakSystem846.literal_weak_system k lam hlam u hu)

/-- **Node `pointwise-transfer` (Step 2a — Generic Open-Set a.e.-to-Pointwise Upgrade):**
On any open subset `U ⊆ ℝ⁴`, if `F : (Fin 4 → ℝ) → KWA1BackgroundInteraction.State` is continuous
on `U` and `g : (Fin 4 → ℝ) → E24` is smooth on `U` with
`(fun z => e24 (F z)) =ᵐ[volume.restrict U] g`, then `fun z => e24 (F z)` and `g` agree at every
point of `U`. -/
theorem eqOn_e24_of_ae_eq_on_open
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {F : (Fin 4 → ℝ) → KWA1BackgroundInteraction.State} (hF : ContinuousOn F U)
    {g : (Fin 4 → ℝ) → E24} (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U)
    (hae : (fun z => e24 (F z)) =ᵐ[volume.restrict U] g) :
    Set.EqOn (fun z => e24 (F z)) g U :=
  MeasureTheory.Measure.eqOn_open_of_ae_eq hae hU
    (e24.continuous.comp_continuousOn hF) hg.continuousOn

/-- **Node `pointwise-transfer` (Steps 2b & 3 — Generic Open-Set Smoothness & `e24.symm` Transport):**
On any open subset `U ⊆ ℝ⁴`, if `F : (Fin 4 → ℝ) → KWA1BackgroundInteraction.State` is continuous
on `U` and `(fun z => e24 (F z)) =ᵐ[volume.restrict U] g` for some `g` smooth on `U`, then both
`fun z => e24 (F z)` and the original `State`-valued field `F` are `C^∞` on `U`. -/
theorem contDiffOn_of_smooth_ae_rep_e24_on_open
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {F : (Fin 4 → ℝ) → KWA1BackgroundInteraction.State} (hF : ContinuousOn F U)
    {g : (Fin 4 → ℝ) → E24} (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U)
    (hae : (fun z => e24 (F z)) =ᵐ[volume.restrict U] g) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => e24 (F z)) U ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) F U := by
  have heq : Set.EqOn (fun z => e24 (F z)) g U :=
    eqOn_e24_of_ae_eq_on_open hU hF hg hae
  have he24F : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => e24 (F z)) U :=
    hg.congr heq
  have hsymm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => e24.symm (e24 (F z))) U :=
    e24.symm.contDiff.comp_contDiffOn he24F
  have hF_eq : (fun z => e24.symm (e24 (F z))) = F :=
    funext fun z => e24.symm_apply_apply (F z)
  rw [hF_eq] at hsymm
  exact ⟨he24F, hsymm⟩

/-- **Node `pointwise-transfer` (Specialized to `KWMW272.lift k u` on `KWMW272.Slab`):**
For any `u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam`, the carrier membership `hu.1.1`
Directly supplies `DifferentiableOn ℝ (KWMW272.lift k u) KWMW272.Slab` and hence
`ContinuousOn (KWMW272.lift k u) KWMW272.Slab`, upgrading any smooth a.e. representative `g` of
`e24 ∘ KWMW272.lift k u` on `KWMW272.Slab` to `ContDiffOn ℝ (∞ : WithTop ℕ∞) (KWMW272.lift k u) KWMW272.Slab`. -/
theorem contDiffOn_lift_of_smooth_ae_rep
    (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    {g : (Fin 4 → ℝ) → E24}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g KWMW272.Slab)
    (hae : (fun z => e24 (KWMW272.lift k u z)) =ᵐ[volume.restrict KWMW272.Slab] g) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (KWMW272.lift k u) KWMW272.Slab :=
  (contDiffOn_of_smooth_ae_rep_e24_on_open
    KWMW272.Slab_open hu.1.1.continuousOn hg hae).2

theorem u4Telescope : ImpCutRegStatements773.U4Telescope := by
  intro hIR4 k lam hlam u hu
  obtain ⟨g, hg, hae⟩ := exists_smooth_ae_rep_e24_lift hIR4 k lam hlam u hu
  exact contDiffOn_lift_of_smooth_ae_rep k lam u hu hg hae

end HordSmoothLiftClosure852
