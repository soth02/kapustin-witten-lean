import Join439
set_option autoImplicit false
noncomputable section
namespace KWEnergyStepC3P7Grade441
open Filter Set
open scoped Topology
open KWEnergyStepC3PT392Bridge416 KWEnergyStepC3PtDiff402 KWEnergyStepC3AK083N361

noncomputable def residual (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : ℝ :=
  d.scalar q - Real.log ‖zc q + (KWTargetApproximation.center d j : ℂ)‖ -
    Real.log (q.2.2 * Rp (KWTargetApproximation.center d j) q)

-- The C0 extension, never the gradient estimate in disguise.
noncomputable def T3bDensity (d : KWTargetApproximation.Data) : Prop :=
  0 < d.a → KWMinimumTarget.ScalarData d → ∀ j : Fin 2, ∀ delta eta : ℝ,
    FBound d j delta eta → ∀ q : Pt, 0 < q.2.2 →
      Rp (KWTargetApproximation.center d j) q < delta → |residual d j q| ≤ eta

theorem center_sq (d : KWTargetApproximation.Data) (j : Fin 2) :
    (KWTargetApproximation.center d j : ℂ)^2 = (d.a : ℂ)^2 := by
  unfold KWTargetApproximation.center
  split_ifs <;> simp

theorem center_ne (d : KWTargetApproximation.Data) (j : Fin 2) (ha : 0 < d.a) :
    KWTargetApproximation.center d j ≠ 0 := by
  unfold KWTargetApproximation.center
  split_ifs <;> simp [ne_of_gt ha]

theorem zeta_eq (p : ℝ) (q : Pt) : zeta p q = zc q - (p : ℂ) := by
  apply Complex.ext <;> simp [zeta, zc]

theorem quotient_cancel (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt)
    (hz : zeta (KWTargetApproximation.center d j) q ≠ 0) :
    (zc q ^ 2 - (d.a : ℂ)^2) / zeta (KWTargetApproximation.center d j) q =
      zc q + (KWTargetApproximation.center d j : ℂ) := by
  apply (div_eq_iff hz).mpr
  rw [zeta_eq, ← center_sq d j]
  ring

theorem residual_bound_off_axis (d : KWTargetApproximation.Data) (j : Fin 2)
    (delta eta : ℝ) (hF : FBound d j delta eta) (q : Pt) (hy : 0 < q.2.2)
    (hz : zeta (KWTargetApproximation.center d j) q ≠ 0)
    (hR : Rp (KWTargetApproximation.center d j) q < delta) : |residual d j q| ≤ eta := by
  have h := hF q hy hz hR
  rw [quotient_cancel d j q hz] at h
  exact h

theorem continuous_Rp (p : ℝ) : Continuous (Rp p) := by
  have h : Rp p = fun q : Pt => Real.sqrt (Sq p q) := funext (Rp_eq p)
  rw [h]
  unfold Sq
  fun_prop

theorem residual_continuous_axis (d : KWTargetApproximation.Data) (j : Fin 2)
    (ha : 0 < d.a) (hs : KWMinimumTarget.ScalarSmooth d) (q : Pt)
    (hy : 0 < q.2.2) (hz : zeta (KWTargetApproximation.center d j) q = 0) :
    ContinuousAt (residual d j) q := by
  have hzc : zc q = (KWTargetApproximation.center d j : ℂ) := by
    rw [zeta_eq] at hz
    exact sub_eq_zero.mp hz
  have hp : (KWTargetApproximation.center d j : ℂ) ≠ 0 := by
    exact_mod_cast center_ne d j ha
  have hn : ‖zc q + (KWTargetApproximation.center d j : ℂ)‖ ≠ 0 := by
    rw [hzc, norm_ne_zero_iff]
    intro h
    have hh : (2 : ℂ) * (KWTargetApproximation.center d j : ℂ) = 0 := by linear_combination h
    exact hp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  have hzccont : Continuous (fun q : Pt => zc q + (KWTargetApproximation.center d j : ℂ)) := by
    have hc : Continuous (fun q : Pt => (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I +
        (KWTargetApproximation.center d j : ℂ)) := by fun_prop
    convert hc using 1
    funext q
    apply Complex.ext <;> simp [zc]
  have hRp : 0 < Rp (KWTargetApproximation.center d j) q := by
    rw [Rp_eq]
    exact Real.sqrt_pos.mpr (Sq_pos _ q hy)
  have hlog1 := hzccont.norm.continuousAt.log hn
  have hlog2 : ContinuousAt (fun q : Pt => Real.log (q.2.2 * Rp (KWTargetApproximation.center d j) q)) q :=
    (continuous_snd.snd.continuousAt.mul (continuous_Rp _).continuousAt).log (mul_pos hy hRp).ne'
  exact ((scalar_diffAt d hs q hy).continuousAt.sub hlog1).sub hlog2

theorem bound_on_axis (p delta eta : ℝ) (g : Pt → ℝ) (q : Pt)
    (hy : 0 < q.2.2) (hR : Rp p q < delta) (hz : zeta p q = 0)
    (hg : ContinuousAt g q)
    (hb : ∀ r : Pt, 0 < r.2.2 → Rp p r < delta → zeta p r ≠ 0 → |g r| ≤ eta) :
    |g q| ≤ eta := by
  have hxq : q.1 = p := by
    have hx : q.1 - p = 0 := by simpa [zeta] using congrArg Complex.re hz
    exact sub_eq_zero.mp hx
  let f : ℝ → Pt := fun x => (x, q.2.1, q.2.2)
  have hf : Tendsto f (𝓝[≠] q.1) (𝓝 q) := by
    have hc : ContinuousAt f q.1 := by dsimp [f]; fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x => |g (f x)|) (𝓝[≠] q.1) (𝓝 |g q|) :=
    hg.abs.tendsto.comp hf
  apply le_of_tendsto hlim
  have hev : ∀ᶠ x in 𝓝[≠] q.1, Rp p (f x) < delta :=
    ((continuous_Rp p).continuousAt.tendsto.comp hf).eventually (gt_mem_nhds hR)
  filter_upwards [hev, self_mem_nhdsWithin] with x hxR hx
  apply hb (f x) hy hxR
  intro hzero
  have hxp : x = p := by
    have hh : x - p = 0 := by simpa [zeta, f] using congrArg Complex.re hzero
    exact sub_eq_zero.mp hh
  exact hx (by simpa [hxp, hxq])

theorem t3bDensity (d : KWTargetApproximation.Data) : T3bDensity d := by
  intro ha hs j delta eta hF q hy hR
  by_cases hz : zeta (KWTargetApproximation.center d j) q = 0
  · exact bound_on_axis _ delta eta (residual d j) q hy hR hz
      (residual_continuous_axis d j ha hs.1 q hy hz)
      (fun r hyr hRr hzr => residual_bound_off_axis d j delta eta hF r hyr hzr hRr)
  · exact residual_bound_off_axis d j delta eta hF q hy hz hR
end KWEnergyStepC3P7Grade441