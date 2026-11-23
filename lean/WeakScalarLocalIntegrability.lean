import WeakScalarData
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Local L2 on an interior compact set suffices for scalar cutoff
integrability in ambient volume. No Hardy or completed-carrier premise. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakScalar
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3CoreIBP
open MeasureTheory Set Filter
open scoped ContDiff

theorem compact_local_l2_integrable (K : Set Point) (hK : IsCompact K)
    (hKH : K⊆halfSpace) (f : Point→ℝ)
    (hf : MemLp f 2 (halfSpaceMeasure.restrict K)) : IntegrableOn f K := by
  have hm : halfSpaceMeasure.restrict K=volume.restrict K :=
    Measure.restrict_restrict_of_subset hKH
  rw [hm] at hf
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.integrable (by norm_num : (1:ENNReal)≤2) hf

theorem local_compact_multiplier_integrable (K : Set Point) (hK : IsCompact K)
    (f b : Point→ℝ) (hf : IntegrableOn f K) (hb : Continuous b)
    (hs : Function.support b⊆K) : Integrable (fun p=>b p*f p) := by
  have hi := hf.mul_continuousOn hb.continuousOn hK
  have hfull : Integrable (fun p=>f p*b p) := hi.integrable_of_forall_not_mem_eq_zero (by
    intro p hp
    have hb0 : b p=0 := by by_contra hn; exact hp (hs hn)
    rw [hb0,mul_zero])
  simpa only [mul_comm] using hfull

theorem scalar_cutoff_zero (chi : Point→ℝ) (p : Point) (hp : p∉tsupport chi) : chi p=0 := by
  by_contra hn
  exact hp (subset_tsupport chi hn)

theorem scalar_cutoff_derivative_zero (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (i : Fin 4)
    (p : Point) (hp : p∉tsupport chi) : D chi i p=0 := by
  rw [D_eq_fderiv chi hc i]
  simp [fderiv_of_not_mem_tsupport ℝ hp]

theorem halfspace_integral_eq_full (f : Point→ℝ)
    (hz : ∀p,p∉halfSpace→f p=0) :
    (∫p,f p ∂halfSpaceMeasure)=∫p,f p :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hz

end KWWeakScalar
