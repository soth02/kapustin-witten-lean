import FamilyConsumer1537
import Input2B4Pointwise530
import Input2B4Scalar533
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Input2B4Mass1539
theorem norm_square_integrable {K : Type} [NormedAddCommGroup K]
    {u : ℝ → K} {μ : Measure ℝ} (hu : MemLp u 2 μ) :
    Integrable (fun R => ‖u R‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hu.1).mp hu

theorem product_integrable {K : Type} [NormedAddCommGroup K]
    {u f : ℝ → K} {μ : Measure ℝ} (hu : MemLp u 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun R => 2 * ‖u R‖ * ‖f R‖) μ := by
  apply ((norm_square_integrable hu).add (norm_square_integrable hf)).mono'
    ((hu.1.norm.const_mul 2).mul hf.1.norm)
  exact Filter.Eventually.of_forall (fun R => by
    change ‖2 * ‖u R‖ * ‖f R‖‖ ≤ ‖u R‖ ^ 2 + ‖f R‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖u R‖ - ‖f R‖)])

theorem density_integrable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {u g : ℝ → K} {μ : Measure ℝ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun R => 2 * (⟪u R, g R⟫_ℂ).re) μ := by
  have hm : AEStronglyMeasurable (fun R => 2 * (⟪u R, g R⟫_ℂ).re) μ :=
    ((hu.1.inner (𝕜 := ℂ) hg.1).re.const_mul 2)
  apply (product_integrable hu hg).mono' hm
  exact Filter.Eventually.of_forall (fun R => by
    change ‖2 * (⟪u R, g R⟫_ℂ).re‖ ≤ 2 * ‖u R‖ * ‖g R‖
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Input2B4Pointwise530.pairing_bound _ _) (by norm_num))

theorem common_endpoints (ρ : ℝ) (G₀ : Set ℝ) (P : ℝ → Prop)
    (hG : G₀ ⊆ Set.Ioo 0 ρ) (hfull : volume (Set.Ioo 0 ρ \ G₀) = 0)
    (hP : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), P R) :
    (G₀ ∩ {R | P R}) ⊆ Set.Ioo 0 ρ ∧
      volume (Set.Ioo 0 ρ \ (G₀ ∩ {R | P R})) = 0 := by
  refine ⟨fun R hR => hG hR.1, ?_⟩
  have hp : ∀ᵐ R ∂volume, R ∈ Set.Ioo 0 ρ → P R := ae_imp_of_ae_restrict hP
  have hg : ∀ᵐ R ∂volume, R ∈ Set.Ioo 0 ρ → R ∈ G₀ := by
    simpa only [ae_iff, _root_.not_imp, Set.setOf_and, Set.setOf_mem_eq, Set.diff_eq] using hfull
  have hall : ∀ᵐ R ∂volume, R ∈ Set.Ioo 0 ρ → R ∈ G₀ ∩ {R | P R} := by
    filter_upwards [hp, hg] with R hp hg
    exact fun hR => ⟨hg hR, hp hR⟩
  simpa only [ae_iff, _root_.not_imp, Set.setOf_and, Set.setOf_mem_eq, Set.diff_eq] using hall
end Input2B4Mass1539
