import PTestConsumer369
import PTestStatic362
import Htail267

set_option autoImplicit false
noncomputable section

namespace Input2RealProductStaticOrth024
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWAlignedAugmentedSource KWA3OutputL2 KWA3StaticTimeSplit KWA1Operator
open KWPTestProduct369 KWHx608 KWSeamm280 KWSzaHtail258
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace InnerProductSpace

/-- Spatial coordinates, in the literal t,x,w,y ordering. -/
noncomputable def spatial (p : Point) : X3 := fun j => p j.succ

/-- The eight input slots; no row permutation is applied here. -/
noncomputable def W (v : X3 → CValue) (p : Point) : Value :=
  ![(liftReal603 v).1 p 0, (liftReal603 v).1 p 1,
    (liftReal603 v).1 p 2, (liftReal603 v).1 p 3,
    (liftReal603 v).2 p 0, (liftReal603 v).2 p 1,
    (liftReal603 v).2 p 2, (liftReal603 v).2 p 3]

/-- The literal inverse signed row permutation, from Htail267. -/
noncomputable def inverseNormalize (z : Value) : Value :=
  fun r k => piTeps r * z (piTsigma r) k

theorem inverse_normalize (z : Value) : inverseNormalize (normalize z) = z := by
  funext r k
  exact piT_normalize z r k

theorem spatial_smooth : ContDiff ℝ ∞ spatial := by
  apply contDiff_pi.mpr
  intro j
  exact contDiff_apply ℝ ℝ j.succ

theorem lift_component_smooth (v : X3 → CValue) (hv : ContDiff ℝ ∞ v)
    (r : Fin 8) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p : Point => (v (spatial p) (r,k)).re) := by
  exact Complex.reCLM.contDiff.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) (r,k)).contDiff.comp
      (hv.comp spatial_smooth))

theorem product_smooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (v : X3 → CValue) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (correctionValue (prodCorr φ (liftReal603 v))) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (hφ.comp (contDiff_apply ℝ ℝ 0)).mul
      (lift_component_smooth v hv (Fin.castAdd 4 i) k)
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (hφ.comp (contDiff_apply ℝ ℝ 0)).mul
      (lift_component_smooth v hv (Fin.natAdd 4 i) k)

/-- The support bound is weaker than Core: it contains no differentiability clause. -/
theorem product_support (φ : ℝ → ℝ) (hφc : HasCompactSupport φ)
    (v : X3 → CValue) (hvc : HasCompactSupport v) :
    ∃ K : Set Point, IsCompact K ∧
      tsupport (correctionValue (prodCorr φ (liftReal603 v))) ⊆ K ∧
      ∀ p ∈ K, spatial p ∈ tsupport v := by
  let insert : ℝ × X3 → Point := fun tx => Fin.cases tx.1 (fun j => tx.2 j)
  have hi : Continuous insert := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact continuous_fst
    · exact (continuous_apply l).comp continuous_snd
  let K := insert '' (tsupport φ ×ˢ tsupport v)
  have hK : IsCompact K := (hφc.prod hvc).image hi
  have hinsert (p : Point) : insert (p 0, spatial p) = p := by
    funext j
    refine Fin.cases rfl (fun l => rfl) j
  refine ⟨K, hK, ?_, ?_⟩
  · apply closure_minimal _ hK.isClosed
    intro p hp
    have hφ : φ (p 0) ≠ 0 := by
      intro hz
      apply hp
      apply Prod.ext <;> funext i k <;>
        simp [correctionValue, prodCorr, hz]
    have hv : v (spatial p) ≠ 0 := by
      intro hz
      change v (fun j => p j.succ) = 0 at hz
      apply hp
      apply Prod.ext <;> funext i k <;>
        simp [correctionValue, prodCorr, liftReal603, spatial, hz]
    exact ⟨(p 0, spatial p), ⟨subset_tsupport φ hφ, subset_tsupport v hv⟩, hinsert p⟩
  · rintro p ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩
    exact hx

theorem product_core (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : X3 → CValue) (hv : Test603 v) :
    KWA2CoreSobolev.Core (prodCorr φ (liftReal603 v)) := by
  obtain ⟨K,hK,hsub,hsp⟩ := product_support φ hφc v hv.2.1
  refine ⟨product_smooth φ hφ v hv.1, hK.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  intro p hp
  have hy := hv.2.2 (hsp p (hsub hp))
  exact hy

theorem normalized_product (d : Data) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (v : X3 → CValue) (hv : Test603 v) (p : Point) :
    normalize (staticLinear d (prodCorr φ (liftReal603 v)) p) =
      deriv φ (p 0) • W v p + φ (p 0) •
        transverseAt d (liftReal603 v) (eT.symm (0, spatial p)) := by
  have ha : ∀ i k, Differentiable ℝ (fun p : Point => (liftReal603 v).1 p i k) :=
    fun i k => (lift_component_smooth v hv.1 (Fin.castAdd 4 i) k).differentiable (by simp)
  have hb : ∀ i k, Differentiable ℝ (fun p : Point => (liftReal603 v).2 p i k) :=
    fun i k => (lift_component_smooth v hv.1 (Fin.natAdd 4 i) k).differentiable (by simp)
  have hcalc := KWPTestConsumer369.P1a_for_P2a φ (liftReal603 v)
    (hφ.differentiable (by simp)) ha hb d p
  have ht := KWPTestStatic359.timeDerivative_zero (liftReal603 v)
    (KWPTestStatic359.liftReal_static v) p
  have hsp : ∀ j : Fin 3, p j.succ = (eT.symm (0, spatial p)) j.succ := by
    intro j
    rw [KWPTestStatic359.eT_spatial]
    rfl
  have hx := KWPTestStatic359.transverseAt_eq d (liftReal603 v)
    (KWPTestStatic359.liftReal_static v) p (eT.symm (0, spatial p)) hsp
  rw [actual_static_time_split, hcalc.1, hcalc.2, ht, smul_zero, add_zero, hx]
  rfl

theorem actual_product_expansion (d : Data) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (v : X3 → CValue) (hv : Test603 v) (p : Point) :
    staticLinear d (prodCorr φ (liftReal603 v)) p =
      inverseNormalize (deriv φ (p 0) • W v p + φ (p 0) •
        transverseAt d (liftReal603 v) (eT.symm (0, spatial p))) := by
  rw [← normalized_product d φ hφ v hv p, inverse_normalize]

/-- This uses an L2 representative, hence the vanishing integral is not totalization. -/
theorem core_pairing (d : Data) (hs : ScalarSmooth d) (f : OutputL2)
    (hf : KWSzaD7251.StaticOrth d hs f) (u : Correction) (hu : KWA2CoreSobolev.Core u) :
    Integrable (fun p => ⟪(f : Point → OutputValue) p, pack (staticLinear d u p)⟫_ℝ)
      KWTargetEnergy.halfSpaceMeasure ∧
    (∫ p, ⟪(f : Point → OutputValue) p, pack (staticLinear d u p)⟫_ℝ
      ∂KWTargetEnergy.halfSpaceMeasure) = 0 := by
  let g := KWA3StaticCore.staticCoreOutput d hs 0 u hu
  have hrep := KWA3StaticCore.staticCoreOutput_represents d hs 0 u hu
  have he : (fun p => ⟪(f : Point → OutputValue) p, (g : Point → OutputValue) p⟫_ℝ) =ᵐ[
      KWTargetEnergy.halfSpaceMeasure]
      (fun p => ⟪(f : Point → OutputValue) p, pack (staticLinear d u p)⟫_ℝ) := by
    filter_upwards [hrep] with p hp
    simp only [KWWeightedAugmentedSource.weightedOutput, KWTargetEnergy.weight,
      Real.rpow_zero, inv_one, one_smul] at hp
    rw [hp]
  refine ⟨(MeasureTheory.L2.integrable_inner f g).congr he, ?_⟩
  rw [← integral_congr_ae he, ← MeasureTheory.L2.inner_def]
  exact hf u hu

/-- P2a: exact real product core, actual spacetime pairing, and actual row formula. -/
theorem P2a (d : Data) (hs : ScalarSmooth d) (f : OutputL2)
    (hf : KWSzaD7251.StaticOrth d hs f) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : X3 → CValue) (hv : Test603 v) :
    KWA2CoreSobolev.Core (prodCorr φ (liftReal603 v)) ∧
    (∫ p, ⟪(f : Point → OutputValue) p, pack (staticLinear d (prodCorr φ (liftReal603 v)) p)⟫_ℝ
      ∂KWTargetEnergy.halfSpaceMeasure) = 0 ∧
    ∀ p : Point, staticLinear d (prodCorr φ (liftReal603 v)) p =
      inverseNormalize (deriv φ (p 0) • W v p + φ (p 0) •
        transverseAt d (liftReal603 v) (eT.symm (0, spatial p))) := by
  have hu := product_core φ hφ hφc v hv
  exact ⟨hu, (core_pairing d hs f hf _ hu).2, actual_product_expansion d φ hφ v hv⟩

end Input2RealProductStaticOrth024
