import Input2ActualAngularPrincipal268
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory

namespace Input2ConePolar483

theorem cone_polar_factor (Φ : Euc3 → ℂ) (χ : ℝ → ℝ) (Δ : Sphere3 → ℂ)
    (hrep : ∀ (ω : Sphere3) (R : ℝ), 0 < R →
      Φ (R • (ω : Euc3)) = Δ ω * ((χ R : ℝ) : ℂ) ^ 2)
    (hΔz : ∀ ω : Sphere3, ¬ (0 < (ω : Euc3) (2 : Fin 3)) → Δ ω = 0) :
    ∫ x, Φ x = (∫ ω, Δ ω ∂((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) *
      (((∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (χ r) ^ 2 : ℝ)) : ℂ) := by
  have hdim : Module.finrank ℝ Euc3 - 1 = 2 := by
    simp [Euc3, finrank_euclideanSpace_fin]
  -- (a) remove the null point `0`
  have ha : ∫ x, Φ x = ∫ x : ({(0 : Euc3)}ᶜ : Set Euc3), Φ x.1
      ∂((volume : Measure Euc3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => Φ x),
      restrict_compl_singleton]
  -- (b) transport along Mathlib's polar homeomorphism
  have hb : ∫ x : ({(0 : Euc3)}ᶜ : Set Euc3), Φ x.1
      ∂((volume : Measure Euc3).comap Subtype.val)
      = ∫ z : Metric.sphere (0 : Euc3) 1 × Set.Ioi (0 : ℝ),
          Δ z.1 * ((χ z.2.1 : ℝ) : ℂ) ^ 2
          ∂((volume : Measure Euc3).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ Euc3 - 1))) := by
    have hmp := (volume : Measure Euc3).measurePreserving_homeomorphUnitSphereProd
    refine Eq.trans ?_ (hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun z : Metric.sphere (0 : Euc3) 1 × Set.Ioi (0 : ℝ) =>
        Δ z.1 * ((χ z.2.1 : ℝ) : ℂ) ^ 2))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have key := hrep (homeomorphUnitSphereProd Euc3 x).1 (homeomorphUnitSphereProd Euc3 x).2.1
      (homeomorphUnitSphereProd Euc3 x).2.2
    have hx : ((homeomorphUnitSphereProd Euc3 x).2.1 •
        ((homeomorphUnitSphereProd Euc3 x).1 : Euc3)) = (x : Euc3) :=
      congrArg Subtype.val ((homeomorphUnitSphereProd Euc3).symm_apply_apply x)
    simp only
    rw [← key, hx]
  -- (c) unconditional product splitting
  have hc : ∫ z : Metric.sphere (0 : Euc3) 1 × Set.Ioi (0 : ℝ),
          Δ z.1 * ((χ z.2.1 : ℝ) : ℂ) ^ 2
          ∂((volume : Measure Euc3).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ Euc3 - 1)))
      = (∫ ω, Δ ω ∂(volume : Measure Euc3).toSphere) *
        ∫ r : Set.Ioi (0 : ℝ), ((χ r.1 : ℝ) : ℂ) ^ 2
          ∂(Measure.volumeIoiPow (Module.finrank ℝ Euc3 - 1)) :=
    integral_prod_mul (fun ω => Δ ω) (fun r : Set.Ioi (0 : ℝ) => ((χ r.1 : ℝ) : ℂ) ^ 2)
  -- (d) Δ vanishes off the open upper cap
  have hd : ∫ ω, Δ ω ∂(volume : Measure Euc3).toSphere
      = ∫ ω, Δ ω ∂((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hω => hΔz ω hω)).symm
  -- (e) the radial factor with density r ^ 2
  have he : ∫ r : Set.Ioi (0 : ℝ), ((χ r.1 : ℝ) : ℂ) ^ 2
          ∂(Measure.volumeIoiPow (Module.finrank ℝ Euc3 - 1))
      = (((∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (χ r) ^ 2 : ℝ)) : ℂ) := by
    rw [hdim]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi
        (fun a : ℝ => Real.toNNReal (a ^ 2) • ((χ a : ℝ) : ℂ) ^ 2),
      ← integral_complex_ofReal]
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), Complex.real_smul]
      push_cast
      ring
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  rw [ha, hb, hc, hd, he]

theorem radial_factor_pos (χ : ℝ → ℝ) (hc : Continuous χ) (hs : HasCompactSupport χ)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (h0 : χ R₀ ≠ 0) :
    0 < ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (χ r) ^ 2 := by
  have hgc : Continuous (fun r : ℝ => r ^ 2 * (χ r) ^ 2) := by fun_prop
  have hgs : HasCompactSupport (fun r : ℝ => r ^ 2 * (χ r) ^ 2) :=
    hs.mono (fun r hr h => hr (by simp [h]))
  have hint : IntegrableOn (fun r : ℝ => r ^ 2 * (χ r) ^ 2) (Set.Ioi 0) :=
    (hgc.integrable_of_hasCompactSupport hgs).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun r : ℝ => r ^ 2 * (χ r) ^ 2) :=
    Filter.Eventually.of_forall fun r => by simp only [Pi.zero_apply]; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hopen : IsOpen (Function.support (fun r : ℝ => r ^ 2 * (χ r) ^ 2) ∩ Set.Ioi 0) :=
    hgc.isOpen_support.inter isOpen_Ioi
  refine hopen.measure_pos volume ⟨R₀, ?_, hR₀⟩
  rw [Function.mem_support]
  exact mul_ne_zero (pow_ne_zero _ hR₀.ne') (pow_ne_zero _ h0)

end Input2ConePolar483
