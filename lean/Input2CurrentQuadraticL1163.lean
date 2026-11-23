import Input2OrdinaryCompactGaugeGraph159
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
set_option autoImplicit false
open MeasureTheory Filter KWSeamm280 KWSzaHtail258
open scoped Topology ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2CurrentQuadraticL1163
/-- One bounded-weight pairing: a.e.-strong measurability and the Hölder (2,2,1) bound,
with the conjugate-first complex inner product of the real-linear images. -/
theorem weighted_pair_bound
  (A B : CValue →L[ℝ] CValue)
  (h : X3 → ℝ) (hh : AEStronglyMeasurable h muX)
  (C : ℝ) (hC : 0 ≤ C)
  (hbound : ∀ᵐ x ∂muX, |h x| ≤ C)
  (u v : X3 → CValue) (hu : MemLp u 2 muX) (hv : MemLp v 2 muX) :
  AEStronglyMeasurable (fun x => (h x : ℂ) * ⟪A (u x), B (v x)⟫_ℂ) muX ∧
    eLpNorm (fun x => (h x : ℂ) * ⟪A (u x), B (v x)⟫_ℂ) 1 muX ≤
      ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
        eLpNorm u 2 muX * eLpNorm v 2 muX := by
  refine ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hh).mul
      ((A.continuous.comp_aestronglyMeasurable hu.1).inner
        (B.continuous.comp_aestronglyMeasurable hv.1))
  · have hK : 0 ≤ C * ‖A‖ * ‖B‖ := by positivity
    have hpt : ∀ᵐ x ∂muX, ‖(h x : ℂ) * ⟪A (u x), B (v x)⟫_ℂ‖ ≤
        C * ‖A‖ * ‖B‖ * ‖u x‖ * ‖v x‖ := by
      filter_upwards [hbound] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖⟪A (u x), B (v x)⟫_ℂ‖ ≤ ‖A (u x)‖ * ‖B (v x)‖ := norm_inner_le_norm _ _
      have h2 : ‖A (u x)‖ ≤ ‖A‖ * ‖u x‖ := A.le_opNorm _
      have h3 : ‖B (v x)‖ ≤ ‖B‖ * ‖v x‖ := B.le_opNorm _
      calc |h x| * ‖⟪A (u x), B (v x)⟫_ℂ‖
          ≤ C * ((‖A‖ * ‖u x‖) * (‖B‖ * ‖v x‖)) := by
            refine mul_le_mul hx ?_ (norm_nonneg _) hC
            exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
        _ = C * ‖A‖ * ‖B‖ * ‖u x‖ * ‖v x‖ := by ring
    calc eLpNorm (fun x => (h x : ℂ) * ⟪A (u x), B (v x)⟫_ℂ) 1 muX
        ≤ eLpNorm (fun x => C * ‖A‖ * ‖B‖ * ‖u x‖ * ‖v x‖) 1 muX :=
          eLpNorm_mono_ae_real hpt
      _ ≤ ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
            eLpNorm u 2 muX * eLpNorm v 2 muX := by
        refine eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) hu.1 hv.1
          (fun a b => C * ‖A‖ * ‖B‖ * ‖a‖ * ‖b‖) (Real.toNNReal (C * ‖A‖ * ‖B‖)) ?_
        refine Filter.Eventually.of_forall (fun x => ?_)
        dsimp only
        rw [Real.coe_toNNReal _ hK, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem weighted_inner_l1_tendsto
  (A B : CValue →L[ℝ] CValue)
  (h : X3 → ℝ) (hh : AEStronglyMeasurable h muX)
  (C : ℝ) (hC : 0 ≤ C)
  (hbound : ∀ᵐ x ∂muX, |h x| ≤ C)
  (f g : X3 → CValue) (fn gn : ℕ → X3 → CValue)
  (hf : MemLp f 2 muX) (hg : MemLp g 2 muX)
  (hfn : ∀ n, MemLp (fn n) 2 muX)
  (hgn : ∀ n, MemLp (gn n) 2 muX)
  (hfconv : Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2 muX)
    atTop (𝓝 (0 : ℝ≥0∞)))
  (hgconv : Tendsto (fun n => eLpNorm (fun x => gn n x - g x) 2 muX)
    atTop (𝓝 (0 : ℝ≥0∞))) :
  Integrable (fun x => (h x : ℂ) * ⟪A (f x), B (g x)⟫_ℂ) muX ∧
    (∀ n, Integrable (fun x =>
      (h x : ℂ) * ⟪A (fn n x), B (gn n x)⟫_ℂ) muX) ∧
    Tendsto (fun n => eLpNorm (fun x =>
      (h x : ℂ) * (⟪A (fn n x), B (gn n x)⟫_ℂ -
        ⟪A (f x), B (g x)⟫_ℂ)) 1 muX)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hfin : ∀ u v : X3 → CValue, MemLp u 2 muX → MemLp v 2 muX →
      Integrable (fun x => (h x : ℂ) * ⟪A (u x), B (v x)⟫_ℂ) muX := by
    intro u v hu hv
    obtain ⟨hm, hb⟩ := weighted_pair_bound A B h hh C hC hbound u v hu hv
    refine memLp_one_iff_integrable.mp ⟨hm, lt_of_le_of_lt hb ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2) hv.2
  refine ⟨hfin f g hf hg, fun n => hfin (fn n) (gn n) (hfn n) (hgn n), ?_⟩
  have hbd : ∀ n, eLpNorm (fun x =>
      (h x : ℂ) * (⟪A (fn n x), B (gn n x)⟫_ℂ - ⟪A (f x), B (g x)⟫_ℂ)) 1 muX ≤
      ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
          eLpNorm (fun x => fn n x - f x) 2 muX * eLpNorm g 2 muX +
        ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
          eLpNorm f 2 muX * eLpNorm (fun x => gn n x - g x) 2 muX +
        ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
          eLpNorm (fun x => fn n x - f x) 2 muX *
            eLpNorm (fun x => gn n x - g x) 2 muX := by
    intro n
    have he : MemLp (fun x => fn n x - f x) 2 muX := (hfn n).sub hf
    have hr : MemLp (fun x => gn n x - g x) 2 muX := (hgn n).sub hg
    obtain ⟨m1, b1⟩ := weighted_pair_bound A B h hh C hC hbound _ g he hg
    obtain ⟨m2, b2⟩ := weighted_pair_bound A B h hh C hC hbound f _ hf hr
    obtain ⟨m3, b3⟩ := weighted_pair_bound A B h hh C hC hbound _ _ he hr
    have hsplit : (fun x =>
        (h x : ℂ) * (⟪A (fn n x), B (gn n x)⟫_ℂ - ⟪A (f x), B (g x)⟫_ℂ)) =
        ((fun x => (h x : ℂ) * ⟪A (fn n x - f x), B (g x)⟫_ℂ) +
          (fun x => (h x : ℂ) * ⟪A (f x), B (gn n x - g x)⟫_ℂ)) +
          (fun x => (h x : ℂ) * ⟪A (fn n x - f x), B (gn n x - g x)⟫_ℂ) := by
      funext x
      simp only [Pi.add_apply, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    exact (eLpNorm_add_le (m1.add m2) m3 le_rfl).trans
      (add_le_add ((eLpNorm_add_le m1 m2 le_rfl).trans (add_le_add b1 b2)) b3)
  have hKtop : ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.coe_ne_top
  have t1 : Tendsto (fun n =>
      ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
        eLpNorm (fun x => fn n x - f x) 2 muX * eLpNorm g 2 muX) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hfconv (Or.inr hKtop))
      (Or.inr hg.2.ne)
    simpa only [mul_zero, zero_mul] using this
  have t2 : Tendsto (fun n =>
      ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
        eLpNorm f 2 muX * eLpNorm (fun x => gn n x - g x) 2 muX) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hgconv (Or.inr (ENNReal.mul_ne_top hKtop hf.2.ne))
    simpa only [mul_zero, zero_mul] using this
  have t3 : Tendsto (fun n =>
      ((Real.toNNReal (C * ‖A‖ * ‖B‖) : NNReal) : ℝ≥0∞) *
        eLpNorm (fun x => fn n x - f x) 2 muX *
          eLpNorm (fun x => gn n x - g x) 2 muX) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hfconv (Or.inr hKtop))
      (Or.inr ENNReal.zero_ne_top) hgconv
      (Or.inr (ENNReal.mul_ne_top hKtop ENNReal.zero_ne_top))
    simpa only [mul_zero, zero_mul] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => zero_le _) hbd
  simpa only [add_zero] using (t1.add t2).add t3
end Input2CurrentQuadraticL1163
