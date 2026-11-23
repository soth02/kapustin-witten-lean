import HordCompactLocalIntegrability843
import HordU4aAllSlabKernelIdentity807
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace HordLiteralWeakSystem846
open HordRouteAU4b1aSymbolTransport826

/-!
# HordLiteralWeakSystem846 (`ORDINARY-HORD-ROUTEA-U4B2-LITERAL-WEAK-SYSTEM-846-Lean`)

Lean formalization of the accepted Written 843 proof (`hord-weaksystem-843-58418d/PROOF.md`, §2)
certifying the literal weak-system antecedent of `ImpCutRegStatements773.InteriorRegularity4Slab24`
(`ImpCutRegStatements773.lean:72-78`) at `A = A24`, `V = V24` (`V24 z = +(z 3)⁻¹ • B1_24`), and the
same transported periodic lift `f z = e24 (KWMW272.lift k u z)` for every `k : ℕ`, `lam < 1`, and
`u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam`.
-/

/-- Proposition 2.1(1) (Written 843): `f = fun z => e24 (KWMW272.lift k u z)` is differentiable on
the open slab `KWMW272.Slab`, paired with the compact-local integrability antecedents from `843`. -/
theorem differentiableOn_e24_lift (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam) :
    DifferentiableOn ℝ (fun z => e24 (KWMW272.lift k u z)) KWMW272.Slab :=
  (HordCompactLocalIntegrability843.corollary_4_2_same_f_antecedents k lam hlam u hu).2.1

/-- Proposition 2.1(2) & 2.2(1a) (Written 843): conjugation of `M444 j` on the `j`-th directional
derivative of `KWMW272.lift k u` by `e24` equals `A24 j` applied to the `j`-th directional
derivative of `fun w => e24 (KWMW272.lift k u w)`. -/
theorem a24_fderiv_e24_lift (k : ℕ) (u : KWMW268.MState k)
    (z : KWTargetPerturbation.Point) (j : Fin 4) :
    A24 j (fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)) =
      e24 (HordR444CoordinateOperator785.M444 j
        (fderiv ℝ (KWMW272.lift k u) z (Pi.single j 1))) := by
  rw [HordCompactLocalIntegrability843.fderiv_e24_lift, ContinuousLinearMap.comp_apply]
  exact a24_conj j (fderiv ℝ (KWMW272.lift k u) z (Pi.single j 1))

/-- Proposition 2.2(1b) (Written 843): conjugation of `(z 3)⁻¹ • B1444` on `KWMW272.lift k u z`
by `e24` equals `V24 z (e24 (KWMW272.lift k u z))` with the positive sign `V24 z = +(z 3)⁻¹ • B1_24`. -/
theorem v24_e24_lift (k : ℕ) (u : KWMW268.MState k)
    (z : KWTargetPerturbation.Point) :
    V24 z (e24 (KWMW272.lift k u z)) =
      (z 3)⁻¹ • e24 (HordR444CoordinateOperator785.B1444 (KWMW272.lift k u z)) := by
  simp only [V24, ContinuousLinearMap.smul_apply, b1_24_conj]

/-- Proposition 2.2(1) (Written 843, node `strong`): transporting the accepted all-Slab kernel
identity `HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero` through `e24` yields the literal
same-`f` strong equation `∑ j, A24 j (∂_j f z) + V24 z (f z) = 0` at every point `z ∈ KWMW272.Slab`
(including all tangential chart seams), paired with `DifferentiableOn ℝ f KWMW272.Slab`. -/
theorem strong_system_e24_lift_on_slab (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam) :
    DifferentiableOn ℝ (fun z => e24 (KWMW272.lift k u z)) KWMW272.Slab ∧
    ∀ z ∈ KWMW272.Slab,
      (∑ j : Fin 4, A24 j
        (fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))) +
        V24 z (e24 (KWMW272.lift k u z)) = 0 := by
  refine ⟨differentiableOn_e24_lift k lam hlam u hu, fun z hz => ?_⟩
  have h807 := HordU4aAllSlabKernelIdentity807.lcoord444_lift_eq_zero k lam u hu z hz
  have he24 := congrArg e24 h807
  simp only [HordR444CoordinateOperator785.Lcoord785, map_add, map_sum, map_smul, map_zero] at he24
  simp only [a24_fderiv_e24_lift, v24_e24_lift]
  exact he24

/-- Proposition 2.2(2) (Written 843, Minus Sign #2): rearranging the strong equation on `KWMW272.Slab`
and scaling by `phi z` gives `-∑ j, A24 j (phi z • ∂_j f z) = +phi z • V24 z (f z)`. -/
theorem neg_sum_a24_smul_fderiv_eq_smul_v24_on_slab (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) {z : Fin 4 → ℝ} (hz : z ∈ KWMW272.Slab) :
    -(∑ j : Fin 4, A24 j (phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))) =
      phi z • V24 z (e24 (KWMW272.lift k u z)) := by
  have hstrong := (strong_system_e24_lift_on_slab k lam hlam u hu).2 z hz
  have hneg : -(∑ j : Fin 4, A24 j
      (fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))) =
    V24 z (e24 (KWMW272.lift k u z)) :=
    neg_eq_iff_add_eq_zero.mpr hstrong
  calc -(∑ j : Fin 4, A24 j (phi z •
          fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)))
    _ = -(∑ j : Fin 4, phi z • A24 j
          (fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))) := by
        simp only [map_smul]
    _ = phi z • -(∑ j : Fin 4, A24 j
          (fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))) := by
        rw [← Finset.smul_sum, smul_neg]
    _ = phi z • V24 z (e24 (KWMW272.lift k u z)) := by
        rw [hneg]

/-- Proposition 2.4(1) (Written 843, node `ibp`, Target Conjunct 1): integrability of
`fun z => fderiv ℝ phi z (Pi.single j 1) • A24 j (e24 (KWMW272.lift k u z))` on
`volume.restrict KWMW272.Slab` from `corollary_4_2_h3ftc_instantiated` and `(A24 j).integrable_comp`. -/
theorem integrable_fderiv_phi_smul_a24 (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ KWMW272.Slab) (j : Fin 4) :
    Integrable (fun z => fderiv ℝ phi z (Pi.single j 1) •
      A24 j (e24 (KWMW272.lift k u z))) (volume.restrict KWMW272.Slab) := by
  have hI1 := (HordCompactLocalIntegrability843.corollary_4_2_h3ftc_instantiated
    k lam hlam u hu phi hphi hc hs j).1
  have hcomp := (A24 j).integrable_comp hI1
  dsimp only at hcomp
  have hfun : (fun z => A24 j (fderiv ℝ phi z (Pi.single j 1) • e24 (KWMW272.lift k u z))) =
      (fun z => fderiv ℝ phi z (Pi.single j 1) • A24 j (e24 (KWMW272.lift k u z))) := by
    funext z
    exact (A24 j).map_smul _ _
  rwa [hfun] at hcomp

/-- Proposition 2.4(2) (Written 843, node `ibp`): integrability of
`fun z => A24 j (phi z • fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))`
on `volume.restrict KWMW272.Slab`, established prior to `integral_finset_sum`. -/
theorem integrable_a24_phi_smul_fderiv (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ KWMW272.Slab) (j : Fin 4) :
    Integrable (fun z => A24 j (phi z •
      fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)))
      (volume.restrict KWMW272.Slab) := by
  have hI2 := (HordCompactLocalIntegrability843.corollary_4_2_h3ftc_instantiated
    k lam hlam u hu phi hphi hc hs j).2.1
  exact (A24 j).integrable_comp hI2

/-- Proposition 2.4(3) (Written 843, node `ibp`, Target Conjunct 2): integrability of
`fun z => phi z • V24 z (e24 (KWMW272.lift k u z))` on `volume.restrict KWMW272.Slab`
via finite-sum integrability of the derivative terms and the all-Slab strong identity. -/
theorem integrable_phi_smul_v24 (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ KWMW272.Slab) :
    Integrable (fun z => phi z • V24 z (e24 (KWMW272.lift k u z)))
      (volume.restrict KWMW272.Slab) := by
  have hsum : Integrable (fun z => ∑ j : Fin 4, A24 j (phi z •
      fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)))
      (volume.restrict KWMW272.Slab) :=
    integrable_finset_sum Finset.univ fun j _ =>
      integrable_a24_phi_smul_fderiv k lam hlam u hu phi hphi hc hs j
  have hneg : Integrable (fun z => -(∑ j : Fin 4, A24 j (phi z •
      fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))))
      (volume.restrict KWMW272.Slab) := hsum.neg
  refine hneg.congr ?_
  filter_upwards [ae_restrict_mem KWMW272.Slab_open.measurableSet] with z hz
  exact neg_sum_a24_smul_fderiv_eq_smul_v24_on_slab k lam hlam u hu phi hz

/-- Theorem 2.5 Step 1 (Written 843, node `assemble`, Minus Sign #1): single-axis CLM commutation
and integration by parts on `volume.restrict KWMW272.Slab`, after establishing `hI1` and `hI2`. -/
theorem integral_fderiv_phi_smul_a24_eq_neg (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ KWMW272.Slab) (j : Fin 4) :
    (∫ z, fderiv ℝ phi z (Pi.single j 1) • A24 j (e24 (KWMW272.lift k u z))
      ∂(volume.restrict KWMW272.Slab)) =
    -(∫ z, A24 j (phi z •
      fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))
      ∂(volume.restrict KWMW272.Slab)) := by
  obtain ⟨hI1, hI2, hIBP⟩ := HordCompactLocalIntegrability843.corollary_4_2_h3ftc_instantiated
    k lam hlam u hu phi hphi hc hs j
  have hfun : (fun z => fderiv ℝ phi z (Pi.single j 1) • A24 j (e24 (KWMW272.lift k u z))) =
      (fun z => A24 j (fderiv ℝ phi z (Pi.single j 1) • e24 (KWMW272.lift k u z))) := by
    funext z
    exact ((A24 j).map_smul _ _).symm
  calc (∫ z, fderiv ℝ phi z (Pi.single j 1) • A24 j (e24 (KWMW272.lift k u z))
        ∂(volume.restrict KWMW272.Slab))
    _ = ∫ z, A24 j (fderiv ℝ phi z (Pi.single j 1) • e24 (KWMW272.lift k u z))
        ∂(volume.restrict KWMW272.Slab) := by rw [hfun]
    _ = A24 j (∫ z, fderiv ℝ phi z (Pi.single j 1) • e24 (KWMW272.lift k u z)
        ∂(volume.restrict KWMW272.Slab)) := (A24 j).integral_comp_comm hI1
    _ = A24 j (-(∫ z, phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)
        ∂(volume.restrict KWMW272.Slab))) := by rw [hIBP]
    _ = -(A24 j (∫ z, phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)
        ∂(volume.restrict KWMW272.Slab))) := (A24 j).map_neg _
    _ = -(∫ z, A24 j (phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))
        ∂(volume.restrict KWMW272.Slab)) := by rw [← (A24 j).integral_comp_comm hI2]

/-- Theorem 2.5 Steps 2–3 (Written 843, node `assemble`, Target Conjunct 3): summing over `j : Fin 4`
after establishing `integrable_a24_phi_smul_fderiv` and substituting the strong equation on `Slab`
cancels the two minus signs to yield the positive right-hand side. -/
theorem sum_integral_fderiv_phi_smul_a24_eq_integral_phi_smul_v24
    (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ KWMW272.Slab) :
    (∑ j : Fin 4, ∫ z, fderiv ℝ phi z (Pi.single j 1) •
      A24 j (e24 (KWMW272.lift k u z)) ∂(volume.restrict KWMW272.Slab)) =
      ∫ z, phi z • V24 z (e24 (KWMW272.lift k u z))
        ∂(volume.restrict KWMW272.Slab) := by
  have hIntA : ∀ j : Fin 4, Integrable (fun z => A24 j (phi z •
      fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)))
      (volume.restrict KWMW272.Slab) :=
    integrable_a24_phi_smul_fderiv k lam hlam u hu phi hphi hc hs
  calc (∑ j : Fin 4, ∫ z, fderiv ℝ phi z (Pi.single j 1) •
        A24 j (e24 (KWMW272.lift k u z)) ∂(volume.restrict KWMW272.Slab))
    _ = ∑ j : Fin 4, -(∫ z, A24 j (phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))
        ∂(volume.restrict KWMW272.Slab)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact integral_fderiv_phi_smul_a24_eq_neg k lam hlam u hu phi hphi hc hs j
    _ = -(∑ j : Fin 4, ∫ z, A24 j (phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1))
        ∂(volume.restrict KWMW272.Slab)) := Finset.sum_neg_distrib
    _ = -(∫ z, (∑ j : Fin 4, A24 j (phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)))
        ∂(volume.restrict KWMW272.Slab)) := by
        rw [← integral_finset_sum Finset.univ (fun j _ => hIntA j)]
    _ = ∫ z, -(∑ j : Fin 4, A24 j (phi z •
        fderiv ℝ (fun w => e24 (KWMW272.lift k u w)) z (Pi.single j 1)))
        ∂(volume.restrict KWMW272.Slab) := by
        rw [← integral_neg]
    _ = ∫ z, phi z • V24 z (e24 (KWMW272.lift k u z))
        ∂(volume.restrict KWMW272.Slab) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem KWMW272.Slab_open.measurableSet] with z hz
        exact neg_sum_a24_smul_fderiv_eq_smul_v24_on_slab k lam hlam u hu phi hz

/-- Theorem 2.5 (Written 843, exact `SKELETON.lean` target): the literal weak-system antecedent of
`ImpCutRegStatements773.InteriorRegularity4Slab24` (`ImpCutRegStatements773.lean:72-78`) at `A24`,
`V24`, and `f z = e24 (KWMW272.lift k u z)`. -/
theorem literal_weak_system (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (phi : (Fin 4 → ℝ) → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ KWMW272.Slab) :
    (∀ j : Fin 4, Integrable (fun z => fderiv ℝ phi z (Pi.single j 1) •
      A24 j (e24 (KWMW272.lift k u z))) (volume.restrict KWMW272.Slab)) ∧
    Integrable (fun z => phi z • V24 z (e24 (KWMW272.lift k u z)))
      (volume.restrict KWMW272.Slab) ∧
    (∑ j : Fin 4, ∫ z, fderiv ℝ phi z (Pi.single j 1) •
      A24 j (e24 (KWMW272.lift k u z)) ∂(volume.restrict KWMW272.Slab)) =
      ∫ z, phi z • V24 z (e24 (KWMW272.lift k u z))
        ∂(volume.restrict KWMW272.Slab) := by
  exact ⟨integrable_fderiv_phi_smul_a24 k lam hlam u hu phi hphi hc hs,
    integrable_phi_smul_v24 k lam hlam u hu phi hphi hc hs,
    sum_integral_fderiv_phi_smul_a24_eq_integral_phi_smul_v24 k lam hlam u hu phi hphi hc hs⟩

end HordLiteralWeakSystem846
