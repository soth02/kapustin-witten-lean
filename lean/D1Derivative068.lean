/-
Packet 068, helper lane A.  The weighted first-derivative bound near the pole.

The clause-3 chart witness of `D1Spec066` is differentiable at the origin, so along the
meridian `t ↦ (s t, 0)` the profile derivative is the chart differential applied to the
tangent `(s' t, 0) = s' t • (1, 0)`.  Since `s t * s' t = -t` the singular factor cancels
EXACTLY, and the weighted derivative is bounded by the operator norm of the differential.
-/
import D1CompactAdmission067

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWGlobal068

open KWPole066 KWCompact061 KWGlobal067

/-! ### The actual curve `s(t) = sqrt (1 - t^2)`. -/

theorem sContinuous068 : Continuous sCurve061 :=
  (continuous_const.sub (continuous_pow 2)).sqrt

theorem sPos068 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < sCurve061 t :=
  Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])

theorem sDeriv068 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt sCurve061 (-t / sCurve061 t) t := by
  have h1 : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hne : (1 : ℝ) - t ^ 2 ≠ 0 := ne_of_gt h1
  have hs0 : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1)
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t).pow 2
  have hq : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * t)) t := by
    simpa using h2.const_sub (1 : ℝ)
  have hc := (Real.hasDerivAt_sqrt hne).comp t hq
  have hval : 1 / (2 * Real.sqrt (1 - t ^ 2)) * (-(2 * t)) = -t / Real.sqrt (1 - t ^ 2) := by
    field_simp
    ring
  show HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t
  rw [← hval]
  exact hc

/-! ### The weighted derivative bound. -/

theorem weighted_deriv_bound068 (zeta : ℝ → Fin 24 → ℂ) (hzeta : KWPole066.D1Spec066 zeta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), ∀ i : Fin 24,
      |KWCompact061.sCurve061 t * KWGlobal067.ud067 zeta t i| ≤ C ∧
      |KWCompact061.sCurve061 t * KWGlobal067.vd067 zeta t i| ≤ C := by
  obtain ⟨-, -, ε, F, hε, hF, hrec⟩ := hzeta
  have hF1 : ContDiffAt ℝ ((0 : ℕ) + 1) F ((0 : ℝ), (0 : ℝ)) := by
    refine hF.of_le ?_
    norm_cast
  obtain ⟨G, ⟨U, hU, hGd⟩, hGc⟩ := contDiffAt_succ_iff_hasFDerivAt.1 hF1
  refine ⟨‖G ((0 : ℝ), (0 : ℝ))‖ + 1, by positivity, ?_⟩
  set A : ℝ := ‖G ((0 : ℝ), (0 : ℝ))‖ with hA
  have hGcont : ContinuousAt G ((0 : ℝ), (0 : ℝ)) := hGc.continuousAt
  have hbd : ∀ᶠ x in nhds ((0 : ℝ), (0 : ℝ)), ‖G x‖ < A + 1 :=
    (hGcont.norm).eventually_lt_const (by linarith)
  have horig : ∀ᶠ x in nhds ((0 : ℝ), (0 : ℝ)), HasFDerivAt F (G x) x ∧ ‖G x‖ < A + 1 := by
    filter_upwards [hU, hbd] with x hx hx2
    exact ⟨hGd x hx, hx2⟩
  have hs1 : sCurve061 (1 : ℝ) = 0 := by norm_num
  have hstend0 : Filter.Tendsto sCurve061 (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℝ)) := by
    have h1 : Filter.Tendsto sCurve061 (nhds (1 : ℝ)) (nhds (sCurve061 (1 : ℝ))) :=
      sContinuous068.continuousAt
    rw [hs1] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hstend : Filter.Tendsto (fun t : ℝ => (sCurve061 t, (0 : ℝ)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((0 : ℝ), (0 : ℝ))) :=
    hstend0.prodMk_nhds tendsto_const_nhds
  have hev1 : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlt : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), t < 1 := self_mem_nhdsWithin
    have hgt : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), (0 : ℝ) < t :=
      (eventually_gt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, hgt] with t h1 h2
    exact ⟨h2, h1⟩
  have hev2 : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), sCurve061 t < ε :=
    hstend0.eventually_lt_const hε
  have hev3 : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1),
      HasFDerivAt F (G (sCurve061 t, (0 : ℝ))) (sCurve061 t, (0 : ℝ)) ∧
        ‖G (sCurve061 t, (0 : ℝ))‖ < A + 1 := hstend.eventually horig
  filter_upwards [hev1, hev2, hev3] with t ht hts hFd
  obtain ⟨hFdt, hnorm⟩ := hFd
  intro i
  have hspos : 0 < sCurve061 t := sPos068 ht
  have hsne : sCurve061 t ≠ 0 := ne_of_gt hspos
  have hcurve : HasDerivAt (fun r : ℝ => (sCurve061 r, (0 : ℝ)))
      ((-t / sCurve061 t, (0 : ℝ)) : ℝ × ℝ) t :=
    (sDeriv068 ht).prodMk (hasDerivAt_const t (0 : ℝ))
  have hcomp : HasDerivAt (fun r : ℝ => F (sCurve061 r, (0 : ℝ)))
      (G (sCurve061 t, (0 : ℝ)) ((-t / sCurve061 t, (0 : ℝ)) : ℝ × ℝ)) t :=
    hFdt.comp_hasDerivAt t hcurve
  have hnb : Set.Ioo (0 : ℝ) 1 ∩ sCurve061 ⁻¹' Set.Iio ε ∈ nhds t :=
    (isOpen_Ioo.inter (isOpen_Iio.preimage sContinuous068)).mem_nhds ⟨ht, hts⟩
  have heq : (fun r : ℝ => F (sCurve061 r, (0 : ℝ))) =ᶠ[nhds t] zeta := by
    filter_upwards [hnb] with r hr
    exact meridian067 zeta ε F hrec hr.1 hr.2
  have hz : HasDerivAt zeta
      (G (sCurve061 t, (0 : ℝ)) ((-t / sCurve061 t, (0 : ℝ)) : ℝ × ℝ)) t :=
    heq.hasDerivAt_iff.1 hcomp
  set N : Fin 24 → ℂ := G (sCurve061 t, (0 : ℝ)) (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) with hNdef
  have hsplit : ((-t / sCurve061 t, (0 : ℝ)) : ℝ × ℝ)
      = (-t / sCurve061 t) • (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
    simp
  have hL : G (sCurve061 t, (0 : ℝ)) ((-t / sCurve061 t, (0 : ℝ)) : ℝ × ℝ)
      = (-t / sCurve061 t) • N := by
    rw [hNdef, hsplit, map_smul]
  rw [hL] at hz
  have hzi : HasDerivAt (fun r : ℝ => zeta r i) (((-t / sCurve061 t) • N) i) t :=
    hasDerivAt_pi.1 hz i
  have hzi' : HasDerivAt (fun r : ℝ => zeta r i) ((-t / sCurve061 t) • N i) t := by
    simpa using hzi
  have hre : HasDerivAt (fun r : ℝ => (zeta r i).re)
      ((-t / sCurve061 t) * (N i).re) t := by
    have := (Complex.reCLM.hasFDerivAt (x := zeta t i)).comp_hasDerivAt t hzi'
    simpa [Function.comp, Complex.smul_re] using this
  have him : HasDerivAt (fun r : ℝ => (zeta r i).im)
      ((-t / sCurve061 t) * (N i).im) t := by
    have := (Complex.imCLM.hasFDerivAt (x := zeta t i)).comp_hasDerivAt t hzi'
    simpa [Function.comp, Complex.smul_im] using this
  have hud : ud067 zeta t i = (-t / sCurve061 t) * (N i).re := hre.deriv
  have hvd : vd067 zeta t i = (-t / sCurve061 t) * (N i).im := him.deriv
  have hone : ‖(((1 : ℝ), (0 : ℝ)) : ℝ × ℝ)‖ = (1 : ℝ) := by
    simp [Prod.norm_def]
  have hNb : ‖N‖ ≤ A + 1 := by
    have h2 : ‖N‖ ≤ ‖G (sCurve061 t, (0 : ℝ))‖ * ‖(((1 : ℝ), (0 : ℝ)) : ℝ × ℝ)‖ := by
      rw [hNdef]; exact (G (sCurve061 t, (0 : ℝ))).le_opNorm _
    rw [hone, mul_one] at h2
    linarith
  have hNi : ‖N i‖ ≤ A + 1 := le_trans (norm_le_pi_norm N i) hNb
  have habs : |t| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcancel : ∀ x : ℝ, sCurve061 t * ((-t / sCurve061 t) * x) = -(t * x) := by
    intro x
    field_simp
    ring
  constructor
  · rw [hud, hcancel, abs_neg, abs_mul]
    have hb : |(N i).re| ≤ A + 1 := le_trans (Complex.abs_re_le_norm (N i)) hNi
    calc |t| * |(N i).re| ≤ 1 * (A + 1) :=
          mul_le_mul habs hb (abs_nonneg _) zero_le_one
      _ = A + 1 := one_mul _
  · rw [hvd, hcancel, abs_neg, abs_mul]
    have hb : |(N i).im| ≤ A + 1 := le_trans (Complex.abs_im_le_norm (N i)) hNi
    calc |t| * |(N i).im| ≤ 1 * (A + 1) :=
          mul_le_mul habs hb (abs_nonneg _) zero_le_one
      _ = A + 1 := one_mul _

end KWGlobal068

#print axioms KWGlobal068.weighted_deriv_bound068
