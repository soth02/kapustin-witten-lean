import P4ForceAbsorption

noncomputable section
namespace KWP4CompactIntegrability
open KWP4Truncation KWP4EnergyAlgebra KWWeakClifford
open MeasureTheory Filter
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α]

theorem square_bound (x C : ℝ) (h : |x| ≤ C) : x^2 ≤ C^2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans h)).2 h

/-- Finite-L weighted square integrability needs only an L2 field. -/
theorem weighted_square_integrable {V : Type*} [NormedAddCommGroup V]
    (μ : Measure α) (L : ℝ) (hL : 0 < L) (η : α → ℝ) (U : α → E) (Z : α → V)
    (hη : AEStronglyMeasurable η μ) (hU : AEStronglyMeasurable U μ)
    (hZ : MemLp Z 2 μ) (Cη : ℝ) (hb : ∀ᵐ p ∂μ, |η p| ≤ Cη) :
    Integrable (fun p => η p^2 * theta L (U p) * ‖Z p‖^2) μ := by
  have ht := (theta_smooth L hL).continuous.comp_aestronglyMeasurable hU
  apply (hZ.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).bdd_mul'
    ((hη.pow 2).mul ht)
  filter_upwards [hb] with p hp
  change ‖η p^2 * theta L (U p)‖ ≤ Cη^2 * L^2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (theta_nonneg L _))]
  exact mul_le_mul (square_bound _ _ hp) (theta_le_cap L hL (U p))
    (theta_nonneg L _) (sq_nonneg Cη)

theorem energy_integrable (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (η : α → ℝ) (U : α → E) (J : α → Fin 4 → E)
    (hη : AEStronglyMeasurable η μ) (hU : AEStronglyMeasurable U μ)
    (hJ : ∀ i, MemLp (fun p => J p i) 2 μ)
    (Cη : ℝ) (hb : ∀ᵐ p ∂μ, |η p| ≤ Cη) :
    Integrable (fun p => η p^2 * theta L (U p) * ∑ i : Fin 4, ‖J p i‖^2) μ := by
  have hi := integrable_finset_sum Finset.univ (fun i _ =>
    weighted_square_integrable μ L hL η U (fun p => J p i) hη hU (hJ i) Cη hb)
  simpa only [Finset.mul_sum] using hi

theorem boundary_integrable (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (a : α → Fin 4 → ℝ) (U : α → E)
    (ha : ∀ i, AEStronglyMeasurable (fun p => a p i) μ) (hU : MemLp U 2 μ)
    (Ca : ℝ) (hb : ∀ i, ∀ᵐ p ∂μ, |a p i| ≤ Ca) :
    Integrable (fun p => theta L (U p) * ‖U p‖^2 * ∑ i : Fin 4, (a p i)^2) μ := by
  have hi := integrable_finset_sum Finset.univ (fun i _ =>
    weighted_square_integrable μ L hL (fun p => a p i) U U (ha i) hU.1 hU Ca (hb i))
  convert hi using 1
  funext p
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem forcing_integrable (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (η : α → ℝ) (U : α → E) (F : α → EuclideanRows)
    (hη : AEStronglyMeasurable η μ) (hU : AEStronglyMeasurable U μ)
    (hF : MemLp F 2 μ) (Cη : ℝ) (hb : ∀ᵐ p ∂μ, |η p| ≤ Cη) :
    Integrable (fun p => η p^2 * theta L (U p) * ‖F p‖^2) μ :=
  weighted_square_integrable μ L hL η U F hη hU hF Cη hb

theorem psi_square_integrable (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (η : α → ℝ) (a : α → Fin 4 → ℝ) (U : α → E) (J : α → Fin 4 → E)
    (hη : AEStronglyMeasurable η μ) (ha : ∀ i, AEStronglyMeasurable (fun p => a p i) μ)
    (hU : MemLp U 2 μ) (hJ : ∀ i, MemLp (fun p => J p i) 2 μ)
    (Cη Ca : ℝ) (hbη : ∀ᵐ p ∂μ, |η p| ≤ Cη)
    (hba : ∀ i, ∀ᵐ p ∂μ, |a p i| ≤ Ca) (i : Fin 4) :
    Integrable (fun p => psiJet L (η p) (a p) (U p) (J p) i ^ 2) μ := by
  have hH := (H_smooth L hL).continuous.comp_aestronglyMeasurable hU.1
  have hd : AEStronglyMeasurable (fun p => dH L (U p) (J p i)) μ := by
    have ht := ((H_smooth L hL).continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
      (hU.1.prodMk (hJ i).1)
    simpa only [fderiv_H L hL] using ht
  have hm : AEStronglyMeasurable (fun p => psiJet L (η p) (a p) (U p) (J p) i ^ 2) μ :=
    (((ha i).mul hH).add (hη.mul hd)).pow 2
  have hiB := weighted_square_integrable μ L hL (fun p => a p i) U U
    (ha i) hU.1 hU Ca (hba i)
  have hiE := weighted_square_integrable μ L hL η U (fun p => J p i)
    hη hU.1 (hJ i) Cη hbη
  apply ((hiB.const_mul 2).add (hiE.const_mul 8)).mono' hm
  exact Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    convert psi_axis_bound L hL (η p) (a p i) (U p) (J p i) using 1
    dsimp [psiJet]
    ring

theorem psi_sum_integrable (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (η : α → ℝ) (a : α → Fin 4 → ℝ) (U : α → E) (J : α → Fin 4 → E)
    (hη : AEStronglyMeasurable η μ) (ha : ∀ i, AEStronglyMeasurable (fun p => a p i) μ)
    (hU : MemLp U 2 μ) (hJ : ∀ i, MemLp (fun p => J p i) 2 μ)
    (Cη Ca : ℝ) (hbη : ∀ᵐ p ∂μ, |η p| ≤ Cη)
    (hba : ∀ i, ∀ᵐ p ∂μ, |a p i| ≤ Ca) :
    Integrable (fun p => ∑ i : Fin 4, psiJet L (η p) (a p) (U p) (J p) i ^ 2) μ :=
  integrable_finset_sum Finset.univ (fun i _ =>
    psi_square_integrable μ L hL η a U J hη ha hU hJ Cη Ca hbη hba i)

/-- A bounded cutoff times an already-integrable moment. -/
theorem cutoff_moment_integrable {V : Type*} [NormedAddCommGroup V]
    (μ : Measure α) (η : α → ℝ) (U : α → V) (n : ℕ)
    (hη : AEStronglyMeasurable η μ) (hU : Integrable (fun p => ‖U p‖^n) μ)
    (Cη : ℝ) (hb : ∀ᵐ p ∂μ, |η p| ≤ Cη) :
    Integrable (fun p => η p^2 * ‖U p‖^n) μ := by
  apply hU.bdd_mul' (hη.pow 2)
  filter_upwards [hb] with p hp
  change ‖η p^2‖ ≤ Cη^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact square_bound _ _ hp

theorem cutoff_moments (μ : Measure α) [IsFiniteMeasure μ]
    (η : α → ℝ) (U : α → E) (hη : AEStronglyMeasurable η μ) (hU : MemLp U 4 μ)
    (Cη : ℝ) (hb : ∀ᵐ p ∂μ, |η p| ≤ Cη) :
    Integrable (fun p => η p^2 * ‖U p‖^4) μ ∧
      Integrable (fun p => η p^2 * ‖U p‖^2) μ := by
  have hu2 : MemLp U 2 μ := hU.mono_exponent (by norm_num)
  exact ⟨cutoff_moment_integrable μ η U 4 hη (hU.integrable_norm_pow (by norm_num)) Cη hb,
    cutoff_moment_integrable μ η U 2 hη (hu2.integrable_norm_pow (by norm_num)) Cη hb⟩

theorem boundary_uniform_integral (μ : Measure α) [IsFiniteMeasure μ]
    (L : ℝ) (hL : 0 < L) (a : α → Fin 4 → ℝ) (U : α → E)
    (ha : ∀ i, AEStronglyMeasurable (fun p => a p i) μ) (hU : MemLp U 4 μ)
    (Ca : ℝ) (hb : ∀ i, ∀ᵐ p ∂μ, |a p i| ≤ Ca) :
    Integrable (fun p => ‖U p‖^4 * ∑ i : Fin 4, (a p i)^2) μ ∧
    (∫ p, theta L (U p) * ‖U p‖^2 * ∑ i : Fin 4, (a p i)^2 ∂μ) ≤
      ∫ p, ‖U p‖^4 * ∑ i : Fin 4, (a p i)^2 ∂μ := by
  have hi := integrable_finset_sum Finset.univ (fun i _ =>
    cutoff_moment_integrable μ (fun p => a p i) U 4 (ha i)
      (hU.integrable_norm_pow (by norm_num)) Ca (hb i))
  have hi0 : Integrable (fun p => ‖U p‖^4 * ∑ i : Fin 4, (a p i)^2) μ := by
    convert hi using 1
    funext p
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨hi0, integral_mono_ae
    (boundary_integrable μ L hL a U ha (hU.mono_exponent (by norm_num)) Ca hb) hi0 ?_⟩
  exact Eventually.of_forall fun p => by
    have hs : 0 ≤ ∑ i : Fin 4, (a p i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have ht := mul_le_mul_of_nonneg_right (theta_le_norm_sq L hL (U p))
      (mul_nonneg (sq_nonneg ‖U p‖) hs)
    change theta L (U p) * ‖U p‖^2 * (∑ i : Fin 4, (a p i)^2) ≤
      ‖U p‖^4 * (∑ i : Fin 4, (a p i)^2)
    calc
      _ = theta L (U p) * (‖U p‖^2 * ∑ i : Fin 4, (a p i)^2) := by ring
      _ ≤ ‖U p‖^2 * (‖U p‖^2 * ∑ i : Fin 4, (a p i)^2) := ht
      _ = _ := by ring

end KWP4CompactIntegrability
