import HardyVectorTail751
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology
namespace KerRealStep5HardyPrimitiveFlux751

theorem primitive_zero_below {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) (hzero : ∀ x, x ≤ c → E x = 0)
    {y : ℝ} (hy : y ≤ c) : (∫ s in (0 : ℝ)..y, E s) = 0 := by
  have he : (∫ s in (0 : ℝ)..y, E s) = ∫ s in (0 : ℝ)..y, (0 : EuclideanSpace ℝ (Fin n)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hzero x (hx.2.trans (max_le hc hy))
  simpa using he

theorem extend_zero_before {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hz : ∀ x ∈ Ioc 0 c, f x = 0) (hi : IntegrableOn f (Ioi c)) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, f x) = ∫ x in Ioi c, f x := by
  have h0 : Integrable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Ioc 0 c)) :=
    integrable_zero ℝ ℝ _
  have he : (fun _ : ℝ => (0 : ℝ)) =ᵐ[volume.restrict (Ioc 0 c)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hz x hx).symm
  have hs : IntegrableOn f (Ioc 0 c) := h0.congr he
  have hu : Ioi (0 : ℝ) = Ioi c ∪ Ioc 0 c := by
    rw [union_comm, Ioc_union_Ioi_eq_Ioi hc]
  rw [hu]
  exact ⟨hi.union hs, integral_union_eq_left_of_forall measurableSet_Ioc hz⟩

/-- Full positive-half-line vector Hardy estimates for continuous sources
vanishing below a positive height. This is a genuine core result, not the
arbitrary measurable source or the three-dimensional A5 proposition. -/
theorem hardy_core {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n))
    (hE : Continuous E) {c : ℝ} (hc : 0 < c) (hzero : ∀ x, x ≤ c → E x = 0) :
    (MemLp E 2 (volume.restrict (Ioi 0)) →
      MemLp (fun y => y⁻¹ • ∫ s in (0 : ℝ)..y, E s) 2 (volume.restrict (Ioi 0)) ∧
      (∫ y in Ioi (0 : ℝ), ‖y⁻¹ • ∫ s in (0 : ℝ)..y, E s‖^2) ≤
        4 * ∫ y in Ioi (0 : ℝ), ‖E y‖^2) ∧
    (MemLp (fun y => y⁻¹ • E y) 2 (volume.restrict (Ioi 0)) →
      MemLp (fun y => (y^2)⁻¹ • ∫ s in (0 : ℝ)..y, E s) 2 (volume.restrict (Ioi 0)) ∧
      (∫ y in Ioi (0 : ℝ), ‖(y^2)⁻¹ • ∫ s in (0 : ℝ)..y, E s‖^2) ≤
        (4/9 : ℝ) * ∫ y in Ioi (0 : ℝ), ‖y⁻¹ • E y‖^2) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, E s) (E y) y := by
    intro y
    exact integral_hasDerivAt_right (hE.intervalIntegrable 0 y)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt
  have hp : Continuous (fun y => ∫ s in (0 : ℝ)..y, E s) :=
    continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hv : (∫ s in (0 : ℝ)..c, E s) = 0 := primitive_zero_below hc.le E hzero le_rfl
  have hzm (k : ℕ) : ∀ y ∈ Ioc 0 c, ‖(y^k)⁻¹ • ∫ s in (0 : ℝ)..y, E s‖^2 = 0 := by
    intro y hy
    rw [primitive_zero_below hc.le E hzero hy.2]
    simp
  have hzs (k : ℕ) : ∀ y ∈ Ioc 0 c, ‖(y^k)⁻¹ • E y‖^2 = 0 := by
    intro y hy; rw [hzero y hy.2]; simp
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun y => (y^k)⁻¹ • ∫ s in (0 : ℝ)..y, E s) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const k).inv.aestronglyMeasurable.smul hp.aestronglyMeasurable
  have hsub : Ioi c ⊆ Ioi (0 : ℝ) := fun _ hx => hc.trans hx
  constructor
  · intro hEi
    have hei : IntegrableOn (fun y => ‖E y‖^2) (Ioi 0) := hEi.norm.integrable_sq
    have ht := hardy_vector_tail_one hc hp hE (fun y _ => hd y) hv (hei.mono_set hsub)
    have hz1 := hzm 1
    simp only [pow_one] at hz1
    obtain ⟨hfi, hfeq⟩ := extend_zero_before hc.le _ hz1 ht.1
    have heq : (∫ y in Ioi (0 : ℝ), ‖E y‖^2) = ∫ y in Ioi c, ‖E y‖^2 :=
      (extend_zero_before hc.le _ (fun y hy => by rw [hzero y hy.2]; simp)
        (hei.mono_set hsub)).2
    refine ⟨?_, ?_⟩
    · have hmeas := hm 1
      simp only [pow_one] at hmeas
      exact (memLp_two_iff_integrable_sq_norm hmeas).2 hfi
    · rw [hfeq, heq]; exact ht.2
  · intro hEi
    have hei : IntegrableOn (fun y => ‖y⁻¹ • E y‖^2) (Ioi 0) := hEi.norm.integrable_sq
    have ht := hardy_vector_tail_two hc hp hE (fun y _ => hd y) hv (hei.mono_set hsub)
    obtain ⟨hfi, hfeq⟩ := extend_zero_before hc.le _ (hzm 2) ht.1
    have hz1 := hzs 1
    simp only [pow_one] at hz1
    have heq := (extend_zero_before hc.le _ hz1 (hei.mono_set hsub)).2
    exact ⟨(memLp_two_iff_integrable_sq_norm (hm 2)).2 hfi, by rw [hfeq, heq]; exact ht.2⟩

end KerRealStep5HardyPrimitiveFlux751
