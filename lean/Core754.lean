import Density754
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology RealInnerProductSpace
namespace KerRealStep5A5Completion754
abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
abbrev RayL2 (n : ℕ) := Lp (EuclideanSpace ℝ (Fin n)) 2 rayMeasure

/-- The dense subspace is concrete: compactly supported continuous sources
which vanish on a whole neighborhood of the endpoint. -/
noncomputable def rayCore (n : ℕ) : Submodule ℝ (RayL2 n) where
  carrier := {u | ∃ g : ℝ → EuclideanSpace ℝ (Fin n), Continuous g ∧
    HasCompactSupport g ∧ (∃ c : ℝ, 0 < c ∧ ∀ x, x ≤ c → g x = 0) ∧
    ∃ hg : MemLp g 2 rayMeasure, hg.toLp g = u}
  zero_mem' := by
    refine ⟨0, continuous_zero, HasCompactSupport.zero, ⟨1, by norm_num, by simp⟩,
      MemLp.zero, rfl⟩
  add_mem' := by
    rintro u v ⟨f, hf, hfs, ⟨c, hc, hfc⟩, hfm, rfl⟩
      ⟨g, hg, hgs, ⟨d, hd, hgd⟩, hgm, rfl⟩
    refine ⟨f + g, hf.add hg, hfs.add hgs, ⟨min c d, lt_min hc hd, ?_⟩,
      hfm.add hgm, (hfm.toLp_add hgm)⟩
    intro x hx
    simp only [Pi.add_apply, hfc x (hx.trans (min_le_left _ _)),
      hgd x (hx.trans (min_le_right _ _)), add_zero]
  smul_mem' := by
    rintro a u ⟨g, hg, hgs, ⟨c, hc, hgc⟩, hgm, rfl⟩
    refine ⟨a • g, hg.const_smul a, ?_, ⟨c, hc, ?_⟩,
      hgm.const_smul a, hgm.toLp_const_smul a⟩
    · exact hgs.smul_left
    · intro x hx
      simp only [Pi.smul_apply, hgc x hx, smul_zero]

theorem rayCore_dense (n : ℕ) : DenseRange (rayCore n).subtypeL := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  obtain ⟨g, hg, hs, hz, hgm, happ⟩ := core_dense (u : ℝ → EuclideanSpace ℝ (Fin n))
    (Lp.memLp u) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  let v : rayCore n := ⟨hgm.toLp g, g, hg, hs, hz, hgm, rfl⟩
  refine ⟨v, ?_⟩
  change dist u (hgm.toLp g) < ε
  rw [Lp.dist_def]
  have heq : ((u : ℝ → EuclideanSpace ℝ (Fin n)) - (hgm.toLp g : ℝ → EuclideanSpace ℝ (Fin n)))
      =ᵐ[rayMeasure] (u : ℝ → EuclideanSpace ℝ (Fin n)) - g := by
    filter_upwards [hgm.coeFn_toLp] with x hx
    simp only [Pi.sub_apply, hx]
  rw [eLpNorm_congr_ae heq]
  exact (ENNReal.toReal_mono (by simp) happ).trans_lt (by rw [ENNReal.toReal_ofReal (by positivity)]; linarith)

theorem toLp_sq {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n)) (hf : MemLp f 2 rayMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂rayMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The normalized second Hardy operator takes f to y^-2 int_0^y s f(s).
This is a core estimate for an unweighted input, suited to completion. -/
theorem normalized_core_two {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) {c : ℝ} (hc : 0 < c) (hz : ∀ x, x ≤ c → f x = 0)
    (hfm : MemLp f 2 rayMeasure) :
    MemLp (fun y => (y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, s • f s) 2 rayMeasure ∧
    (∫ y, ‖(y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, s • f s‖ ^ 2 ∂rayMeasure) ≤
      (4 / 9 : ℝ) * ∫ y, ‖f y‖ ^ 2 ∂rayMeasure := by
  have heq : (fun y : ℝ => y⁻¹ • (y • f y)) =ᵐ[rayMeasure] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp [smul_smul, ne_of_gt (show 0 < y from hy)]
  have hm : MemLp (fun y : ℝ => y⁻¹ • (y • f y)) 2 rayMeasure := (memLp_congr_ae heq).2 hfm
  have h := (KerRealStep5HardyPrimitiveFlux751.hardy_core (fun s => s • f s)
    (continuous_id.smul hf) hc (fun x hx => by simp [hz x hx])).2 hm
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [heq] with y hy
  rw [hy]

end KerRealStep5A5Completion754
