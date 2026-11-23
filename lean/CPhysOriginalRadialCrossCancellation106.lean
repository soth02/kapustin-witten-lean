import CPhysOriginalFourierLogRadius078
import CPhysOriginalFourierSupport079
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff

namespace CPhysOriginalRadialCrossCancellation106

/-- The conjugate-first real current is the derivative of half the
coordinate Euclidean square. The public finite-Pi norm is never used. -/
theorem coordinate_half_square_hasDerivAt
    {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun u => ((f u).re ^ 2 + (f u).im ^ 2) / 2)
      (starRingEnd ℂ (f t) * d).re t := by
  have hr : HasDerivAt (fun u => (f u).re) d.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi : HasDerivAt (fun u => (f u).im) d.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  convert ((hr.pow 2).add (hi.pow 2)).div_const 2 using 1 <;>
    simp [Complex.mul_re, Complex.star_def] <;> ring

/-- At a legal fixed height, the literal radial derivative is the
coordinate derivative in log-radius, including at h=1. -/
theorem radialDeriv_eq_coordinate_deriv
    (v : KWA3StaticSlices.SliceCorrection) (n : ℤ)
    (t : ℝ) (h : KWCPhys363.Height) (k : Fin 24) :
    KWCPhys363.radialDeriv v n t (h : ℝ) k =
      deriv (fun u => KWCPhys363.prof v n u h k) t := by
  simp only [KWCPhys363.radialDeriv, KWCPhys363.extend, dif_pos h.property]

theorem original_radial_pairing_integrable_and_integral_zero
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (h : KWCPhys363.Height) :
    let J : ℝ → ℝ := fun t =>
      (∑ k : Fin 24,
        starRingEnd ℂ (KWCPhys363.prof v n t h k) *
          KWCPhys363.radialDeriv v n t (h : ℝ) k).re
    Integrable J volume ∧ (∫ t : ℝ, J t) = 0 := by
  dsimp only
  let f : ℝ → KWCPhys363.C24 := fun t => KWCPhys363.prof v n t h
  let J : ℝ → ℝ := fun t =>
    (∑ k : Fin 24, starRingEnd ℂ (f t k) *
      KWCPhys363.radialDeriv v n t (h : ℝ) k).re
  let Q : ℝ → ℝ := fun t =>
    ∑ k : Fin 24, ((f t k).re ^ 2 + (f t k).im ^ 2) / 2
  have hs : ∀ k : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => f t k) :=
    contDiff_pi.mp
      (CPhysOriginalFourierLogRadius078.original_profile_log_radius_contDiff v hv n h)
  have hQ : ContDiff ℝ (∞ : WithTop ℕ∞) Q := by
    exact ContDiff.sum (fun k _ =>
      (((Complex.reCLM.contDiff.comp (hs k)).pow 2).add
        ((Complex.imCLM.contDiff.comp (hs k)).pow 2)).div_const 2)
  have hd : ∀ t, HasDerivAt Q (J t) t := by
    intro t
    have hc : ∀ k : Fin 24,
        HasDerivAt (fun u => ((f u k).re ^ 2 + (f u k).im ^ 2) / 2)
          (starRingEnd ℂ (f t k) * KWCPhys363.radialDeriv v n t (h : ℝ) k).re t := by
      intro k
      rw [radialDeriv_eq_coordinate_deriv]
      exact coordinate_half_square_hasDerivAt ((hs k).differentiable (by simp) t).hasDerivAt
    simpa only [Q, J, map_sum] using HasDerivAt.sum (fun k _ => hc k)
  have hderiv : deriv Q = J := funext (fun t => (hd t).deriv)
  obtain ⟨lo, hi, eps, hlohi, heps, hsupport⟩ :=
    CPhysOriginalFourierSupport079.original_profile_common_support v hv
  have hzero : ∀ t, t < lo ∨ hi < t → Q t = 0 := by
    intro t ht
    have hz : f t = 0 := hsupport n t h (ht.elim Or.inl (fun ht => Or.inr (Or.inl ht)))
    simp [Q, hz]
  have hsupp : Function.support Q ⊆ Set.Icc lo hi := by
    intro t ht
    by_contra hn
    have he : t < lo ∨ hi < t := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hn
    exact ht (hzero t he)
  have hcompact : HasCompactSupport Q :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hJcont : Continuous J := by
    rw [← hderiv]
    exact hQ.continuous_deriv (by simp)
  have hJcompact : HasCompactSupport J := by
    rw [← hderiv]
    exact hcompact.deriv
  have hJint : Integrable J volume := hJcont.integrable_of_hasCompactSupport hJcompact
  have htsupp : tsupport Q ⊆ Set.Icc lo hi :=
    isClosed_Icc.closure_subset_iff.mpr hsupp
  have hJsupp : Function.support J ⊆ Set.Ioc (lo - 1) (hi + 1) := by
    rw [← hderiv]
    intro t ht
    have hb := htsupp (support_deriv_subset ht)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hFTC : (∫ t in (lo - 1)..(hi + 1), J t) = Q (hi + 1) - Q (lo - 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      hJint.intervalIntegrable
  have hzleft : Q (lo - 1) = 0 := hzero _ (Or.inl (by linarith))
  have hzright : Q (hi + 1) = 0 := hzero _ (Or.inr (by linarith))
  have hwhole : (∫ t : ℝ, J t) = 0 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hJsupp, hFTC,
      hzleft, hzright, sub_self]
  exact ⟨hJint, hwhole⟩

end CPhysOriginalRadialCrossCancellation106
