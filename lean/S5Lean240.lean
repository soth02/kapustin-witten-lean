import Split228
import A3StaticCommutator
import MinimumTarget

/-!
# Job energy-stepc3-s5-lean-240 (ENERGY-STEPC3-S5-Lean): Lean twin of StepC3 leaf S5 (080 X)

080 X (compact-leaves-xig-written-080/REVIEW.md:27): `H(χv) = χHv + σ(∇χ)v` for real scalar `χ`.
Review 232 (b) accepts the guarded typed Prop (PROOF.md:22 of job 232):
`∀ d, ValidData d → ScalarData d → ∀ χ smooth real, ∀ v hv, Hpt d (χ•v) = χ•Hpt d v + σ(∇χ)v` pointwise,
with `χ•v` componentwise on the pair `SliceCorrection` (232 D2).
Here `σ(∇χ)v` is `Σ_i (∇χ)_i • matrixAction (symbol i) (fieldValue v.1 v.2)` (KPS principal symbol rows,
`KWPrincipalSymbol.symbol`), normalized and packed exactly like `Hpt`; the gradient has a zero time row
(as `sliceJets` does).  Proof: the literal spatial product rule plus the accepted row identities
`KWA3StaticCommutator.rows_scalar_product` / `commutator_symbol` (roadmap-063) and the 146 linearity rows.
No hypothesis beyond smoothness of `χ` and `SliceCore v` is used; `ValidData`/`ScalarData` are carried as guards only.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S5Lean240

open scoped ContDiff

/-- Componentwise cutoff multiplication `χ•v` on the pair `SliceCorrection` (232 D2). -/
noncomputable def cutoffMul (χ : KWA3StaticSlices.SpatialPoint → ℝ) (v : KWA3StaticSlices.SliceCorrection) :
    KWA3StaticSlices.SliceCorrection :=
  (fun z => χ z • v.1 z, fun z => χ z • v.2 z)

/-- Spatial gradient of `χ` in the four-axis layout of `sliceJets` (zero time row). -/
noncomputable def spatialGrad (χ : KWA3StaticSlices.SpatialPoint → ℝ) (z : KWA3StaticSlices.SpatialPoint) :
    Fin 4 → ℝ :=
  fun axis => Fin.cases 0 (fun j => KWA3StaticSlices.spatialCoordDeriv χ z j) axis

/-- `σ(ξ)v` at a point: the KPS principal symbol rows contracted with `ξ`, normalized and packed like `Hpt`. -/
noncomputable def sigmaPt (ξ : Fin 4 → ℝ) (a b : KWStaticKWAlgebra.Fields) : KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
    (∑ i : Fin 4, ξ i • KWA3TransverseSymmetry.matrixAction (KWPrincipalSymbol.symbol i)
      (KWA3TransverseSymmetry.fieldValue a b)))

/-- The unguarded S5 body at data `d` (080 X, pointwise). -/
def S5Body (d : KWTargetApproximation.Data) : Prop :=
  ∀ (χ : KWA3StaticSlices.SpatialPoint → ℝ), ContDiff ℝ ∞ χ →
    ∀ (v : KWA3StaticSlices.SliceCorrection), KWA3SliceCore.SliceCore v →
      ∀ z : KWA3StaticSlices.SpatialPoint,
        KWE3HExt146.Hpt d (cutoffMul χ v) z =
          χ z • KWE3HExt146.Hpt d v z + sigmaPt (spatialGrad χ z) (v.1 z) (v.2 z)

/-- **S5 as accepted by review 232 (b)**: guarded by `ValidData d` and `ScalarData d`. -/
def S5 : Prop :=
  ∀ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d → S5Body d

/-- Literal spatial product rule for `spatialCoordDeriv`. -/
theorem spatialCoordDeriv_mul (χ f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (z : KWA3StaticSlices.SpatialPoint) (j : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv (fun q => χ q * f q) z j =
      χ z * KWA3StaticSlices.spatialCoordDeriv f z j + KWA3StaticSlices.spatialCoordDeriv χ z j * f z := by
  have hl : Differentiable ℝ (fun s : ℝ => Function.update z j s) := by
    rw [differentiable_pi]
    intro i
    by_cases h : i = j
    · subst h; simpa using differentiable_id
    · simpa [Function.update_of_ne h] using differentiable_const (z i)
  have hχ' : DifferentiableAt ℝ (fun s => χ (Function.update z j s)) (z j) :=
    ((hχ.differentiable (by simp)) _).comp _ (hl _)
  have hf' : DifferentiableAt ℝ (fun s => f (Function.update z j s)) (z j) :=
    ((hf.differentiable (by simp)) _).comp _ (hl _)
  unfold KWA3StaticSlices.spatialCoordDeriv
  rw [deriv_mul hχ' hf']
  simp only [Function.update_eq_self]
  ring

/-- Jets of `χ • A`: `χ ∂A + (∇χ) A` in the `sliceJets` layout. -/
theorem sliceJets_cutoff (χ : KWA3StaticSlices.SpatialPoint → ℝ) (A : KWA3StaticSlices.SliceField)
    (hχ : ContDiff ℝ ∞ χ) (hA : ∀ i k, ContDiff ℝ ∞ (fun q => A q i k)) (z : KWA3StaticSlices.SpatialPoint) :
    KWA3StaticSlices.sliceJets (fun q => χ q • A q) z =
      fun i j k => χ z * KWA3StaticSlices.sliceJets A z i j k + spatialGrad χ z i * A z j k := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [KWA3StaticSlices.sliceJets, spatialGrad]
  · simp only [KWA3StaticSlices.sliceJets, spatialGrad, Fin.cases_succ, Pi.smul_apply, smul_eq_mul]
    exact spatialCoordDeriv_mul χ (fun q => A q i k) hχ (hA i k) z j

/-- **S5 body proved** at every `d` (no use of the guards). -/
theorem s5Body (d : KWTargetApproximation.Data) : S5Body d := by
  intro χ hχ v hv z
  have h1 := sliceJets_cutoff χ v.1 hχ (KWE3HExt146.fst_smooth hv) z
  have h2 := sliceJets_cutoff χ v.2 hχ (KWE3HExt146.snd_smooth hv) z
  simp only [KWE3HExt146.Hpt, KWA3StaticSlices.transverse, cutoffMul, sigmaPt]
  rw [h1, h2, KWA3StaticCommutator.rows_scalar_product, KWA3StaticCommutator.commutator_symbol,
    KWE3HExt146.normalize_add, KWE3HExt146.pack_add, KWE3HExt146.normalize_smul, KWE3HExt146.pack_smul]

/-- **S5 (guarded, review 232 (b)) proved.** -/
theorem s5 : S5 := fun d _hd _hs => s5Body d

end KWEnergyStepC3S5Lean240

#print axioms KWEnergyStepC3S5Lean240.spatialCoordDeriv_mul
#print axioms KWEnergyStepC3S5Lean240.sliceJets_cutoff
#print axioms KWEnergyStepC3S5Lean240.s5Body
#print axioms KWEnergyStepC3S5Lean240.s5
