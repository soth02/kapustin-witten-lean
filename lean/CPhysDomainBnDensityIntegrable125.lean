import CPhysDomainBnDensityBound125
import CPhysDomainBnDensityContinuity119
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory
namespace CPhysDomainBnDensityIntegrable125
theorem domain_bnDensity_integrable
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    IntegrableOn
      (fun h : ℝ => KWCPhys363.square
        (KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h))
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨C, hC0, hC⟩ := CPhysDomainBnDensityBound125.domain_bnDensity_bounded n g hg
  have hcont := CPhysDomainBnDensityContinuity119.domain_bnDensity_continuousOn_interior n g hg
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const.2 (Or.inr measure_Ioo_lt_top)
  refine Integrable.mono' hconst (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro h hh
  have hnn : 0 ≤ KWCPhys363.square
      (KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h) := by
    unfold KWCPhys363.square
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hC h hh
theorem domain_Bn_eq_ofReal_integral
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    KWCPhys363.Bn n g =
      ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1,
        KWCPhys363.square
          (KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h)) := by
  unfold KWCPhys363.Bn
  refine (ofReal_integral_eq_lintegral_ofReal (domain_bnDensity_integrable n g hg) ?_).symm
  refine Filter.Eventually.of_forall ?_
  intro h
  show (0 : ℝ) ≤ KWCPhys363.square
      (KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h)
  unfold KWCPhys363.square
  exact Finset.sum_nonneg fun k _ => sq_nonneg _
end CPhysDomainBnDensityIntegrable125
