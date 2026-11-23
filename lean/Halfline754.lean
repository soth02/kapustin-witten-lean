import Identification754
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology RealInnerProductSpace
namespace KerRealStep5A5Completion754

/-- The original, unnormalized, two Hardy inequalities on the positive ray,
for every measurable L2 source in the appropriate weighted class. -/
theorem hardy_arbitrary {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    (MemLp E 2 rayMeasure →
      MemLp (fun y => y⁻¹ • ∫ s in (0 : ℝ)..y, E s) 2 rayMeasure ∧
      (∫ y, ‖y⁻¹ • ∫ s in (0 : ℝ)..y, E s‖ ^ 2 ∂rayMeasure) ≤
        4 * ∫ y, ‖E y‖ ^ 2 ∂rayMeasure) ∧
    (MemLp (fun y => y⁻¹ • E y) 2 rayMeasure →
      MemLp (fun y => (y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, E s) 2 rayMeasure ∧
      (∫ y, ‖(y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, E s‖ ^ 2 ∂rayMeasure) ≤
        (4 / 9 : ℝ) * ∫ y, ‖y⁻¹ • E y‖ ^ 2 ∂rayMeasure) := by
  constructor
  · intro hE
    have hk : hardyKernel (0 : Fin 2) E = (fun y => y⁻¹ • ∫ s in (0 : ℝ)..y, E s) := by
      funext y; simp [hardyKernel]
    have h := halfline_hardy (0 : Fin 2) E hE
    rw [hk] at h
    simpa [hardyConstant, show (2 : ℝ)^2 = 4 by norm_num] using h
  · intro hE
    let f : ℝ → EuclideanSpace ℝ (Fin n) := fun s => s⁻¹ • E s
    have he : (fun s : ℝ => s • f s) =ᵐ[rayMeasure] E := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simp [f, smul_smul, ne_of_gt (show 0 < s from hs)]
    have hk : hardyKernel (1 : Fin 2) f =ᵐ[rayMeasure]
        (fun y => (y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, E s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [hardyKernel, Fin.val_one, pow_one]
      rw [ray_integral_congr he (show 0 < y from hy).le]
    obtain ⟨hm, hb⟩ := halfline_hardy (1 : Fin 2) f hE
    refine ⟨hm.ae_eq hk, ?_⟩
    have hi : (∫ y, ‖hardyKernel (1 : Fin 2) f y‖ ^ 2 ∂rayMeasure) =
        ∫ y, ‖(y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, E s‖ ^ 2 ∂rayMeasure := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hk] with y hy
      rw [hy]
    rw [hi] at hb
    simpa [hardyConstant, f, show (2 / 3 : ℝ)^2 = 4 / 9 by norm_num] using hb

/-- The weighted source also has a genuine interval integral at its anchor;
the value of E at zero is immaterial for this oriented integral. -/
theorem weighted_intervalIntegrable {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n))
    (hE : MemLp (fun s => s⁻¹ • E s) 2 rayMeasure) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable E volume 0 y := by
  have hi := kernel_intervalIntegrable (1 : Fin 2) (fun s => s⁻¹ • E s) hE hy
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [smul_smul, ne_of_gt hs.1]

end KerRealStep5A5Completion754
