import Mathlib.Analysis.Calculus.Deriv.Support
import PrimitiveWeak1430
import WeakConstant1430
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ContDiff
namespace Input2WeakAC533

theorem ac_of_weak_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (ρ : ℝ) (hρ : 0 < ρ) (z g : ℝ → F)
    (hz : LocallyIntegrableOn z (Set.Ioo 0 ρ))
    (hg : LocallyIntegrableOn g (Set.Ioo 0 ρ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 ρ → ∫ b, deriv φ b • z b = -∫ b, φ b • g b) :
    ∃ y : ℝ → F, ContinuousOn y (Set.Ioo 0 ρ) ∧
      (∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), y R = z R) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < ρ → y t - y s = ∫ r in s..t, g r := by
  let P : ℝ → F := fun b => ∫ r in (ρ / 2)..b, g r
  have hb : ρ / 2 ∈ Set.Ioo 0 ρ := ⟨by linarith, by linarith⟩
  obtain ⟨hP, hPw⟩ := Input2WeakODE402.primitive_weak_deriv hb g hg
  have hPl : LocallyIntegrableOn P (Set.Ioo 0 ρ) :=
    hP.locallyIntegrableOn measurableSet_Ioo
  have hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 ρ → ∫ b, deriv φ b • (z b - P b) = 0 := by
    intro φ hφ hc hs
    have hd : Continuous (deriv φ) :=
      (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
    have hds : tsupport (deriv φ) ⊆ Set.Ioo 0 ρ :=
      (closure_minimal support_deriv_subset (isClosed_tsupport φ)).trans hs
    have hiz := Input2WeakODE402.integrable_test_smul hz hd hc.deriv hds
    have hiP := Input2WeakODE402.integrable_test_smul hPl hd hc.deriv hds
    simp_rw [smul_sub]
    rw [integral_sub hiz hiP, hweak φ hφ hc hs, hPw φ hφ hc hs, sub_self]
  obtain ⟨C, hC⟩ := Input2WeakODE402.ae_const_of_weak_deriv_zero hρ
    (fun b => z b - P b) (hz.sub hPl) hw
  refine ⟨fun b => P b + C, hP.add continuousOn_const, ?_, ?_⟩
  · apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hC] with b hb
    intro hbi
    exact (add_comm (P b) C).trans (sub_eq_iff_eq_add.mp (hb hbi)).symm
  · intro s t hs hst ht
    have hsI : s ∈ Set.Ioo 0 ρ := ⟨hs, lt_trans hst ht⟩
    have htI : t ∈ Set.Ioo 0 ρ := ⟨lt_trans hs hst, ht⟩
    simpa only [add_sub_add_right_eq_sub] using
      (intervalIntegral.integral_interval_sub_left
        (Input2WeakODE402.intervalIntegrable_of_locallyIntegrableOn_1430 g hg hb htI)
        (Input2WeakODE402.intervalIntegrable_of_locallyIntegrableOn_1430 g hg hb hsI))
end Input2WeakAC533
