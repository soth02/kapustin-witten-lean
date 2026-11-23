import CPhysOriginalMixedDensityMajorant183
import Mathlib.MeasureTheory.Integral.IntegrableOn
set_option autoImplicit false
open MeasureTheory
namespace JPIIntegrability

/-- A scalar strip continuity and compact-time bound suffice; no iterated
integral or Fubini theorem is used. -/
theorem integrable_of_strip_bound (f : ℝ × ℝ → ℝ) (lo hi C : ℝ)
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1))
    (hbound : ∀ t h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 → |f (t,h)| ≤ C)
    (hzero : ∀ t h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      (t < lo ∨ hi < t) → f (t,h) = 0) :
    Integrable f ((volume : Measure ℝ).prod
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  classical
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    (volume.restrict (Set.Ioo (0 : ℝ) 1))
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  let R : Set (ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.Ioo (0 : ℝ) 1
  have hm : μ = ((volume : Measure ℝ).prod volume).restrict S := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := volume)
        Set.univ (Set.Ioo (0 : ℝ) 1))
  have hmS : AEStronglyMeasurable f μ := by
    rw [hm]
    exact hf.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioo)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Ioo
  have hfin : μ R < ⊤ := by
    dsimp only [μ, R]
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hmajor : Integrable (R.indicator (fun _ : ℝ × ℝ => C)) μ :=
    (integrableOn_const.2 (Or.inr hfin)).integrable_indicator hR
  apply hmajor.mono' hmS
  have hmem : ∀ᵐ th ∂μ, th ∈ S := by
    rw [hm]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)
  filter_upwards [hmem] with th hth
  by_cases ht : th.1 ∈ Set.Icc lo hi
  · have hthR : th ∈ R := ⟨ht, hth.2⟩
    rw [Set.indicator_of_mem hthR]
    simpa only [Real.norm_eq_abs] using hbound th.1 th.2 hth.2
  · have hout : th.1 < lo ∨ hi < th.1 := by
      by_cases hlt : th.1 < lo
      · exact Or.inl hlt
      · exact Or.inr (lt_of_not_ge (fun hhi => ht ⟨le_of_not_gt hlt, hhi⟩))
    have hthR : th ∉ R := fun h => ht h.1
    rw [Set.indicator_of_not_mem hthR, hzero th.1 th.2 hth.2 hout, norm_zero]

end JPIIntegrability
