import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! [H3-FTC] (444 PROOF.md §2 (H3)(iii); Rudin RCA 7.21 + Fubini, as consumed):
for f differentiable at every point of an open U ⊆ R^4 with f and ∂_j f locally integrable on U,
and a smooth test function φ with compact support in U, ∫_U (∂_j φ) f = -∫_U φ ∂_j f.
Stated as a Prop and proved from the pinned Mathlib
(`integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`, IntegrationByParts.lean:159). -/
set_option autoImplicit false
noncomputable section
namespace ImpCutRegH3FTC773
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- [H3-FTC], consumed form: weak partial derivative = classical partial derivative for a function
differentiable at every point of an open set, with locally integrable value and partials. -/
def H3FTC : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set (Fin 4 → ℝ)), IsOpen U →
  ∀ f : (Fin 4 → ℝ) → E, DifferentiableOn ℝ f U →
    (∀ K : Set (Fin 4 → ℝ), IsCompact K → K ⊆ U →
      IntegrableOn f K volume ∧
      ∀ j : Fin 4, IntegrableOn (fun z => fderiv ℝ f z (Pi.single j 1)) K volume) →
  ∀ φ : (Fin 4 → ℝ) → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
  ∀ j : Fin 4,
    Integrable (fun z => fderiv ℝ φ z (Pi.single j 1) • f z) (volume.restrict U) ∧
    Integrable (fun z => φ z • fderiv ℝ f z (Pi.single j 1)) (volume.restrict U) ∧
    (∫ z, fderiv ℝ φ z (Pi.single j 1) • f z ∂(volume.restrict U)) =
      -(∫ z, φ z • fderiv ℝ f z (Pi.single j 1) ∂(volume.restrict U))

theorem one_le_infty : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

set_option maxHeartbeats 800000 in
theorem h3ftc_holds : H3FTC := by
  intro E _ _ U hU f hf hint φ hφ hφc hφU j
  have hφd : Differentiable ℝ φ := hφ.differentiable one_le_infty
  have hφ'c : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_le_infty
  have hK : IsCompact (tsupport φ) := hφc
  obtain ⟨hfK, hdfK⟩ := hint (tsupport φ) hK hφU
  have hA_K : IntegrableOn (fun z => fderiv ℝ φ z (Pi.single j 1) • f z) (tsupport φ) volume :=
    hfK.continuousOn_smul ((hφ'c.clm_apply continuous_const).continuousOn) hK
  have hB_K : IntegrableOn (fun z => φ z • fderiv ℝ f z (Pi.single j 1)) (tsupport φ) volume :=
    (hdfK j).continuousOn_smul hφd.continuous.continuousOn hK
  have hG_K : IntegrableOn (fun z => φ z • f z) (tsupport φ) volume :=
    hfK.continuousOn_smul hφd.continuous.continuousOn hK
  have hA0 : ∀ z, z ∉ tsupport φ → fderiv ℝ φ z (Pi.single j 1) • f z = 0 := by
    intro z hz
    rw [fderiv_of_not_mem_tsupport ℝ hz]
    simp
  have hB0 : ∀ z, z ∉ tsupport φ → φ z • fderiv ℝ f z (Pi.single j 1) = 0 := by
    intro z hz
    rw [image_eq_zero_of_nmem_tsupport hz]
    simp
  have hG0 : ∀ z, z ∉ tsupport φ → φ z • f z = 0 := by
    intro z hz
    rw [image_eq_zero_of_nmem_tsupport hz]
    simp
  have hA : Integrable (fun z => fderiv ℝ φ z (Pi.single j 1) • f z) volume :=
    hA_K.integrable_of_forall_not_mem_eq_zero hA0
  have hB : Integrable (fun z => φ z • fderiv ℝ f z (Pi.single j 1)) volume :=
    hB_K.integrable_of_forall_not_mem_eq_zero hB0
  have hGi : Integrable (fun z => φ z • f z) volume :=
    hG_K.integrable_of_forall_not_mem_eq_zero hG0
  have hG : ∀ x, HasFDerivAt (fun z => φ z • f z)
      (φ x • fderiv ℝ f x + (fderiv ℝ φ x).smulRight (f x)) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxU : x ∈ U := hφU hx
      have hfx : DifferentiableAt ℝ f x := (hf x hxU).differentiableAt (hU.mem_nhds hxU)
      exact (hφd x).hasFDerivAt.smul hfx.hasFDerivAt
    · have hxs : x ∉ tsupport (fun z => φ z • f z) := fun h =>
        hx (tsupport_smul_subset_left (fun z => φ z) (fun z => f z) h)
      have h0 : HasFDerivAt (fun z => φ z • f z) (0 : (Fin 4 → ℝ) →L[ℝ] E) x :=
        HasFDerivAt.of_nmem_tsupport ℝ hxs
      have h00 : φ x • fderiv ℝ f x + (fderiv ℝ φ x).smulRight (f x) = 0 := by
        rw [image_eq_zero_of_nmem_tsupport hx, fderiv_of_not_mem_tsupport ℝ hx]
        ext w
        simp
      rw [h00]
      exact h0
  have hconst : ∀ x, HasFDerivAt (fun _ : Fin 4 → ℝ => (1 : ℝ))
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) x := fun x => hasFDerivAt_const 1 x
  have hf'g : Integrable (fun x => ContinuousLinearMap.lsmul ℝ ℝ
      ((0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (Pi.single j 1)) (φ x • f x)) volume := by
    simp
  have hfg' : Integrable (fun x => ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ)
      ((φ x • fderiv ℝ f x + (fderiv ℝ φ x).smulRight (f x)) (Pi.single j 1))) volume := by
    refine (hB.add hA).congr (Eventually.of_forall fun x => ?_)
    simp
  have hfg : Integrable (fun x => ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ) (φ x • f x)) volume := by
    refine hGi.congr (Eventually.of_forall fun x => ?_)
    simp
  have hibp := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (v := (Pi.single j 1 : Fin 4 → ℝ)) (B := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    hf'g hfg' hfg hconst hG
  have hsum : (∫ x, (φ x • fderiv ℝ f x (Pi.single j 1) +
      fderiv ℝ φ x (Pi.single j 1) • f x) ∂volume) = 0 := by
    simpa using hibp
  rw [integral_add hB hA] at hsum
  have hAU : ∀ x, x ∉ U → fderiv ℝ φ x (Pi.single j 1) • f x = 0 := fun x hx =>
    hA0 x (fun h => hx (hφU h))
  have hBU : ∀ x, x ∉ U → φ x • fderiv ℝ f x (Pi.single j 1) = 0 := fun x hx =>
    hB0 x (fun h => hx (hφU h))
  refine ⟨hA.integrableOn, hB.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hAU,
    setIntegral_eq_integral_of_forall_compl_eq_zero hBU]
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)

/-- 444 (H3)(ii) supplies L² on compacts; on a compact set (finite volume) this gives the
L¹ hypotheses of `H3FTC`. -/
theorem integrableOn_of_memLp_two {E : Type} [NormedAddCommGroup E] {g : (Fin 4 → ℝ) → E}
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (hg : MemLp g 2 (volume.restrict K)) :
    IntegrableOn g K volume := by
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact hg.integrable (by norm_num)

end ImpCutRegH3FTC773
