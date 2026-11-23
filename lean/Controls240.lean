import S5Lean240
import Fixture146

/-! Controls for job energy-stepc3-s5-lean-240 (C1 branch_live, C2 guard-drop + mutants, C3 no-disguise stamp, census). -/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S5Controls240

open scoped ContDiff

-- density is invariant under the signed row permutation `normalize` (A3StaticTimeSplit.lean:17).
theorem density_normalize (r : KWAlignedAugmentedSource.Value) :
    KWAlignedAugmentedSource.density (KWA3StaticTimeSplit.normalize r) = KWAlignedAugmentedSource.density r := by
  simp [KWAlignedAugmentedSource.density, KWA3StaticTimeSplit.normalize, Fin.sum_univ_succ]
  ring

-- 080 X second clause at the typed layer: |σ(ξ)v|² = |ξ|² |v|² (ξ with the zero time row included).
theorem sigmaPt_norm_sq (g : Fin 4 → ℝ) (a b : KWStaticKWAlgebra.Fields) :
    ‖KWEnergyStepC3S5Lean240.sigmaPt g a b‖ ^ 2 =
      (∑ i : Fin 4, (g i) ^ 2) * ‖KWA3OutputL2.pack (KWA3TransverseSymmetry.fieldValue a b)‖ ^ 2 := by
  rw [KWEnergyStepC3S5Lean240.sigmaPt, ← KWA3StaticCommutator.commutator_symbol, KWA3OutputL2.pack_norm_sq,
    density_normalize, ← KWA3OutputL2.pack_norm_sq, KWA3StaticCommutator.commutator_norm_sq]

-- the coordinate cutoff χ z = z 0 has spatial derivative 1 along axis 0 at every point.
theorem coord_deriv_one (z : KWA3StaticSlices.SpatialPoint) :
    KWA3StaticSlices.spatialCoordDeriv (fun q => q 0) z 0 = 1 := by
  simp [KWA3StaticSlices.spatialCoordDeriv]

theorem chi_smooth : ContDiff ℝ ∞ (fun q : KWA3StaticSlices.SpatialPoint => q 0) := contDiff_apply ℝ ℝ 0

theorem v0_at_c0 : (KWFixture146.v0).1 KWFixture146.c0 = fun _ _ => 1 := by
  funext i k
  exact KWFixture146.φ.one_of_mem_closedBall (Metric.mem_closedBall_self KWFixture146.φ.rIn_pos.le)

-- σ-term at the fixture is nonzero (its square norm is ≥ 12).
theorem sigma_live :
    KWEnergyStepC3S5Lean240.sigmaPt (KWEnergyStepC3S5Lean240.spatialGrad (fun q => q 0) KWFixture146.c0)
      ((KWFixture146.v0).1 KWFixture146.c0) ((KWFixture146.v0).2 KWFixture146.c0) ≠ 0 := by
  intro h
  have hn := sigmaPt_norm_sq (KWEnergyStepC3S5Lean240.spatialGrad (fun q => q 0) KWFixture146.c0)
    ((KWFixture146.v0).1 KWFixture146.c0) ((KWFixture146.v0).2 KWFixture146.c0)
  rw [h, norm_zero, KWA3OutputL2.pack_norm_sq, v0_at_c0] at hn
  have hg : (1 : ℝ) ≤ ∑ i : Fin 4, (KWEnergyStepC3S5Lean240.spatialGrad (fun q => q 0) KWFixture146.c0 i) ^ 2 := by
    have h1 : KWEnergyStepC3S5Lean240.spatialGrad (fun q => q 0) KWFixture146.c0 1 = 1 := coord_deriv_one _
    have := Finset.single_le_sum (f := fun i => (KWEnergyStepC3S5Lean240.spatialGrad (fun q => q 0)
      KWFixture146.c0 i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (1 : Fin 4))
    simpa [h1] using this
  have hd : KWAlignedAugmentedSource.density
      (KWA3TransverseSymmetry.fieldValue (fun _ _ => 1) ((KWFixture146.v0).2 KWFixture146.c0)) = 12 := by
    simp [KWAlignedAugmentedSource.density, KWA3TransverseSymmetry.fieldValue, KWFixture146.v0, Fin.sum_univ_succ]
    norm_num
  rw [hd] at hn
  nlinarith

-- C1 branch_live: with the guards firing (any proofs of ValidData d, ScalarData d), s5 yields a live
-- instance at the accepted SliceCore fixture v0 (Fixture146:19,35) where the σ(∇χ)v term is nonzero and
-- χ(c0) = 0, so H(χ v0)(c0) is exactly the commutator term and is nonzero.
theorem branch_live (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) :
    KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul (fun q => q 0) KWFixture146.v0) KWFixture146.c0 ≠ 0 := by
  have h := KWEnergyStepC3S5Lean240.s5 d hd hs (fun q => q 0) chi_smooth KWFixture146.v0 KWFixture146.v0_core
    KWFixture146.c0
  have hc : (KWFixture146.c0 : KWA3StaticSlices.SpatialPoint) 0 = 0 := by simp [KWFixture146.c0]
  rw [h, hc, zero_smul, zero_add]
  exact sigma_live

-- C2a (guard drop, R4): the ScalarData-free Prop is NOT false: it compiles, for every d, with or without ValidData.
theorem s5_drop_scalarData : ∀ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d →
    KWEnergyStepC3S5Lean240.S5Body d := fun d _ => KWEnergyStepC3S5Lean240.s5Body d
theorem s5_drop_both_guards : ∀ d : KWTargetApproximation.Data, KWEnergyStepC3S5Lean240.S5Body d :=
  KWEnergyStepC3S5Lean240.s5Body

-- C2b (operator-drop mutant, seam level on s5Body): dropping the σ(∇χ)v term is false (compiled negation).
theorem mutant_drop_sigma_false (d : KWTargetApproximation.Data) :
    ¬ (∀ (χ : KWA3StaticSlices.SpatialPoint → ℝ), ContDiff ℝ ∞ χ →
      ∀ (v : KWA3StaticSlices.SliceCorrection), KWA3SliceCore.SliceCore v → ∀ z,
        KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul χ v) z = χ z • KWE3HExt146.Hpt d v z) := by
  intro hm
  have h1 := hm (fun q => q 0) chi_smooth KWFixture146.v0 KWFixture146.v0_core KWFixture146.c0
  have h2 := KWEnergyStepC3S5Lean240.s5Body d (fun q => q 0) chi_smooth KWFixture146.v0 KWFixture146.v0_core
    KWFixture146.c0
  rw [h1] at h2
  exact sigma_live (by simpa using h2.symm)

-- C2c (sign-flip mutant): H(χv) = χHv − σ(∇χ)v is false (compiled negation).
theorem mutant_sign_flip_false (d : KWTargetApproximation.Data) :
    ¬ (∀ (χ : KWA3StaticSlices.SpatialPoint → ℝ), ContDiff ℝ ∞ χ →
      ∀ (v : KWA3StaticSlices.SliceCorrection), KWA3SliceCore.SliceCore v → ∀ z,
        KWE3HExt146.Hpt d (KWEnergyStepC3S5Lean240.cutoffMul χ v) z =
          χ z • KWE3HExt146.Hpt d v z - KWEnergyStepC3S5Lean240.sigmaPt (KWEnergyStepC3S5Lean240.spatialGrad χ z)
            (v.1 z) (v.2 z)) := by
  intro hm
  have h1 := hm (fun q => q 0) chi_smooth KWFixture146.v0 KWFixture146.v0_core KWFixture146.c0
  have h2 := KWEnergyStepC3S5Lean240.s5Body d (fun q => q 0) chi_smooth KWFixture146.v0 KWFixture146.v0_core
    KWFixture146.c0
  rw [h1] at h2
  have h3 : (2 : ℝ) • KWEnergyStepC3S5Lean240.sigmaPt (KWEnergyStepC3S5Lean240.spatialGrad (fun q => q 0)
      KWFixture146.c0) ((KWFixture146.v0).1 KWFixture146.c0) ((KWFixture146.v0).2 KWFixture146.c0) = 0 := by
    have h4 := add_left_cancel ((sub_eq_add_neg _ _).symm.trans h2)
    rw [two_smul]
    nth_rewrite 1 [← h4]
    exact neg_add_cancel _
  exact sigma_live ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

-- C2d (term-drop mutant on spatialCoordDeriv_mul): dropping the ∂χ·f term is false at χ = f = q 0, z = ![1,0,0].
theorem mutant_product_rule_drop_false :
    ¬ (∀ (χ f : KWA3StaticSlices.SpatialPoint → ℝ), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ f → ∀ z (j : Fin 3),
      KWA3StaticSlices.spatialCoordDeriv (fun q => χ q * f q) z j = χ z * KWA3StaticSlices.spatialCoordDeriv f z j) := by
  intro hm
  have h1 := hm (fun q => q 0) (fun q => q 0) chi_smooth chi_smooth ![1, 0, 0] 0
  have h2 := KWEnergyStepC3S5Lean240.spatialCoordDeriv_mul (fun q => q 0) (fun q => q 0) chi_smooth chi_smooth
    ![1, 0, 0] 0
  rw [h1, coord_deriv_one] at h2
  norm_num at h2

end KWEnergyStepC3S5Controls240

-- C3 (C4 stamp): constants in the bodies of S5 / S5Body; StepC3, coreElement, restrictKE, KsetE, MemLp must be absent.
open Lean in
run_cmd do
  let env ← getEnv
  for n in [``KWEnergyStepC3S5Lean240.S5, ``KWEnergyStepC3S5Lean240.S5Body] do
    let some ci := env.find? n | throwError "missing {n}"
    let cs := ci.value!.getUsedConstants
    logInfo m!"STAMP name={n}"
    logInfo m!"STAMP_CONSTS {cs.toList}"
    for bad in [``KWEnergyCoreTLean228.StepC3, ``KWE3JetCarrier121.coreElement, ``KWE3RestrictK147Rev.restrictKE,
        ``KWE3RestrictK147Rev.KsetE, ``MeasureTheory.MemLp] do
      logInfo m!"STAMP_ABSENT name={n} const={bad} absent={!cs.contains bad}"

-- full owned-module axiom census: every constant defined in S5Lean240 and Controls240.
open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`S5Lean240]
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    let owned := match env.getModuleIdxFor? n with
      | some i => mods.contains env.header.moduleNames[i.toNat]!
      | none => true
    if owned && (n.getPrefix == `KWEnergyStepC3S5Lean240 || n.getPrefix == `KWEnergyStepC3S5Controls240) && !n.isInternal then
      names := names.push n
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let axs ← Lean.collectAxioms n
    logInfo m!"CENSUS name={n}"
    logInfo m!"CENSUS_AXIOMS {axs.toList} sorryAx={axs.contains ``sorryAx}"
