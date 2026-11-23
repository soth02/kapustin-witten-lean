import DecayNeg
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory Filter Topology
namespace KWDecayNeg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Truncated bounds are not used as totalized integrals: continuity first supplies
integrability on every compact subinterval, then monotone exhaustion supplies it at zero. -/
theorem square_integrable {delta B : ℝ} {v : ℝ → E} (hd : 0 < delta)
    (hc : ContinuousOn v (Ioc 0 delta)) (hb : SquareBound delta B v) :
    IntegrableOn (fun s => ‖v s‖ ^ 2) (Ioc 0 delta) := by
  let a : ℕ → ℝ := fun n => delta * (1 / ((n : ℝ) + 1))
  have ha : ∀ n, a n ∈ Ioc 0 delta := by
    intro n
    dsimp [a]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor
    · positivity
    · apply mul_le_of_le_one_right hd.le
      exact (div_le_one (by positivity)).2 (by linarith)
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : ∀ n, IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume (a n) delta := by
    intro n
    apply ((hc.mono (show Icc (a n) delta ⊆ Ioc 0 delta from
      fun s hs => ⟨(ha n).1.trans_le hs.1, hs.2⟩)).norm.pow 2).intervalIntegrable_of_Icc (ha n).2
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := B) (fun n => (hi n).1) ht
  apply Eventually.of_forall
  intro n
  have h := hb (a n) (ha n)
  rw [intervalIntegral.integral_of_le (ha n).2] at h
  simpa only [Real.norm_eq_abs, abs_sq] using h

theorem equation_continuous {lam delta : ℝ} {v g : ℝ → E}
    (hv : Equation lam delta v g) : ContinuousOn v (Ioc 0 delta) := by
  intro s hs
  exact (hv s hs).continuousAt.continuousWithinAt

/-- A nonzero pure homogeneous term cannot be square integrable on the physical side. -/
theorem homogeneous_not_square_integrable {lam delta : ℝ} (hlam : lam < -(1 / 2 : ℝ))
    (hd : 0 < delta) {u : E} (hu : u ≠ 0) :
    ¬ IntegrableOn (fun s : ℝ => ‖(s ^ lam : ℝ) • u‖ ^ 2) (Ioo 0 delta) := by
  intro h
  have he : (fun s : ℝ => ‖(s ^ lam : ℝ) • u‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 delta)]
      (fun s : ℝ => s ^ (2 * lam) * ‖u‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_pow,
      ← Real.rpow_mul_natCast hs.1.le]
    congr 2 <;> ring
  have h' := h.congr he
  have hn : IsUnit (‖u‖ ^ 2) := isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  exact negative_power_not_integrable hlam hd ((integrable_mul_const_iff hn _).mp h')

end KWDecayNeg
