import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Input2B4Gloc535

theorem weighted_memLp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {v : ℝ → K} {a c : ℝ} (ha : 0 < a)
    (hv : MemLp v 2 (volume.restrict (Ioo a c))) (b : ℝ) :
    MemLp (fun R => ((b / R : ℝ) : ℂ) • v R) 2 (volume.restrict (Ioo a c)) := by
  have hm : AEStronglyMeasurable (fun R : ℝ => ((b / R : ℝ) : ℂ))
      (volume.restrict (Ioo a c)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_id)).aestronglyMeasurable
  apply hv.of_le_mul (hm.smul hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
  have hR0 : 0 < R := ha.trans hR.1
  have hb : |b / R| ≤ |b| / a := by
    rw [abs_div, abs_of_pos hR0]
    exact div_le_div_of_nonneg_left (abs_nonneg b) ha (le_of_lt hR.1)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hb (norm_nonneg (v R))

theorem g_local {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Γ T : K →L[ℂ] K) (β ρ : ℝ) (u f n : ℝ → K)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hn : MemLp n 2 (volume.restrict (Set.Ioo 0 ρ))) :
    (∀ a c : ℝ, 0 < a → a < c → c < ρ →
      MemLp (fun R => Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
        ((1 / R : ℝ) : ℂ) • Γ (n R)) 2 (volume.restrict (Set.Ioo a c))) ∧
    LocallyIntegrableOn (fun R => Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
      ((1 / R : ℝ) : ℂ) • Γ (n R)) (Set.Ioo 0 ρ) := by
  have hi : ∀ a c : ℝ, 0 < a → a < c → c < ρ →
      MemLp (fun R => Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
        ((1 / R : ℝ) : ℂ) • Γ (n R)) 2 (volume.restrict (Ioo a c)) := by
    intro a c ha _ hc
    have hs : Ioo a c ⊆ Ioo 0 ρ := fun R hR => ⟨ha.trans hR.1, hR.2.trans hc⟩
    have hu' := hu.mono_measure (Measure.restrict_mono hs le_rfl)
    have hf' := hf.mono_measure (Measure.restrict_mono hs le_rfl)
    have hn' := hn.mono_measure (Measure.restrict_mono hs le_rfl)
    exact ((Γ.comp_memLp' (T.comp_memLp' hf')).sub (weighted_memLp ha hu' β)).sub
      (weighted_memLp ha (Γ.comp_memLp' hn') 1)
  refine ⟨hi, ?_⟩
  intro x hx
  refine ⟨Ioo (x / 2) ((x + ρ) / 2), ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  · exact (hi (x / 2) ((x + ρ) / 2) (by linarith [hx.1])
      (by linarith [hx.1, hx.2]) (by linarith [hx.2])).integrable (by norm_num)

end Input2B4Gloc535
