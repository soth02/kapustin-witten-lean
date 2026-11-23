import Principal371
import Cutoff371

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace KWExh371

theorem cutoff_convergence
    (χ : ℕ → KWSeamm280.X3 → ℝ)
    (hχc : ∀ n, Continuous (χ n))
    (hχ01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχ1 : ∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (𝓝 1))
    (g : ℕ → Fin 3 → KWSeamm280.X3 → ℝ)
    (hgc : ∀ n j, Continuous (g n j))
    (C : ℝ)
    (hg : ∀ n j x, |g n j x| ≤ C / ((n : ℝ) + 1))
    (u w : KWSzaHtail258.Carrier KWSeamm280.muX)
    (a b : ℕ → KWSzaHtail258.Carrier KWSeamm280.muX)
    (ha : ∀ n, (a n : KWSeamm280.X3 → KWSzaHtail258.CValue)
      =ᵐ[KWSeamm280.muX] fun x => ((χ n x : ℝ) : ℂ) •
        (u : KWSeamm280.X3 → KWSzaHtail258.CValue) x)
    (hb : ∀ n, (b n : KWSeamm280.X3 → KWSzaHtail258.CValue)
      =ᵐ[KWSeamm280.muX] fun x => ((χ n x : ℝ) : ℂ) •
        (w : KWSeamm280.X3 → KWSzaHtail258.CValue) x +
        ∑ j : Fin 3, ((g n j x : ℝ) : ℂ) • KWPairPrincipal314.principal j
          ((u : KWSeamm280.X3 → KWSzaHtail258.CValue) x)) :
    Filter.Tendsto a Filter.atTop (𝓝 u) ∧
    Filter.Tendsto b Filter.atTop (𝓝 w) := by
  constructor
  · apply cutoff_L2_limit χ hχ01 hχ1 u a
    intro n
    filter_upwards [ha n] with x hx
    exact hx.trans (KWLeibSmul359.cast_smul (χ n x) (u x))
  · let d : ℕ → KWSzaHtail258.Carrier KWSeamm280.muX := fun n =>
      (cutoff_memLp (χ n) (hχc n) (hχ01 n) w).toLp (fun x => χ n x • w x)
    have hdn : ∀ n, (d n : KWSeamm280.X3 → KWSzaHtail258.CValue)
        =ᵐ[KWSeamm280.muX] fun x => χ n x • w x := fun n =>
      (cutoff_memLp (χ n) (hχc n) (hχ01 n) w).coeFn_toLp
    have hd : Tendsto d atTop (𝓝 w) := cutoff_L2_limit χ hχ01 hχ1 w d hdn
    let r : ℕ → KWSzaHtail258.Carrier KWSeamm280.muX := fun n => b n - d n
    have hrn : ∀ n, (r n : KWSeamm280.X3 → KWSzaHtail258.CValue)
        =ᵐ[KWSeamm280.muX] fun x =>
          ∑ j : Fin 3, (g n j x : ℂ) • KWPairPrincipal314.principal j (u x) := by
      intro n
      filter_upwards [Lp.coeFn_sub (b n) (d n), hb n, hdn n] with x hsub hbx hdx
      change (b n - d n) x = _
      rw [hsub]
      simp only [Pi.sub_apply]
      rw [hbx, hdx, KWLeibSmul359.cast_smul]
      simp only [add_sub_cancel_left]
    have hC : 0 ≤ C := (abs_nonneg (g 0 0 0)).trans (by simpa using hg 0 0 0)
    have hrbound : ∀ n, ‖r n‖ ≤
        ((C / ((n : ℝ) + 1)) * ∑ j : Fin 3, ‖principalCLM j‖) * ‖u‖ := by
      intro n
      exact gradient_L2_bound (r n) u (g n) (C / ((n : ℝ) + 1))
        (div_nonneg hC (by positivity)) (hg n) (hrn n)
    have hr : Tendsto r atTop (𝓝 0) := by
      apply squeeze_zero_norm hrbound
      simpa only [zero_mul] using
        ((reciprocal_limit C).mul_const (∑ j : Fin 3, ‖principalCLM j‖)).mul_const ‖u‖
    have hsum := hd.add hr
    have he : (fun n => d n + r n) = b := by
      funext n
      dsimp only [r]
      abel
    simpa only [he, add_zero] using hsum

end KWExh371
