import CPhysWeightedHardyApplicationCtl534
import CPhysDomainHardyPotential120
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
namespace CPhysDomainWeightedHardyWindow120
theorem domain_weighted_hardy_window
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    (∫ h in (0 : ℝ)..b,
        (1 / (4 * h ^ 2) + 3 / 4) * KWCPhys363.square (KWCPhys363.extend g h)) ≤
      ∫ h in (0 : ℝ)..b,
        KWCPhys363.p h * KWCPhys363.square (KWCPhys363.heightDeriv g h) := by
  classical
  let L : ℝ → ℝ := fun h =>
    (1 / (4 * h ^ 2) + 3 / 4) * KWCPhys363.square (KWCPhys363.extend g h)
  let E : ℝ → ℝ := fun h =>
    KWCPhys363.p h * KWCPhys363.square (KWCPhys363.heightDeriv g h)
  let D : ℝ → ℝ := fun h =>
    -(1 / (2 * h ^ 2) + 1 / 2) * KWCPhys363.square (KWCPhys363.extend g h) +
      KWCPhys363.p h / h *
        (∑ k : Fin 24, starRingEnd ℂ (KWCPhys363.extend g h k) *
          KWCPhys363.heightDeriv g h k).re
  let Φ : ℝ → ℝ := fun h =>
    KWCPhys363.p h / (2 * h) * KWCPhys363.square (KWCPhys363.extend g h)
  obtain ⟨ε, hε, hcollar⟩ := hg.2
  have hz : ∀ x : ℝ, x < ε → KWCPhys363.extend g x = 0 := by
    intro x hx
    unfold KWCPhys363.extend
    split_ifs with hh
    · exact hcollar ⟨x, hh⟩ hx
    · rfl
  have hdz : ∀ x : ℝ, x < ε → KWCPhys363.heightDeriv g x = 0 := by
    intro x hx
    ext k
    change deriv (fun y => KWCPhys363.extend g y k) x = 0
    have heq : (fun y => KWCPhys363.extend g y k) =ᶠ[nhds x]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp only [hz y hy, Pi.zero_apply]
    rw [heq.deriv_eq]
    simp
  have hzero : ∀ x : ℝ, x < ε → L x = 0 ∧ E x = 0 ∧ D x = 0 ∧ Φ x = 0 := by
    intro x hx
    simp [L, E, D, Φ, hz x hx, hdz x hx, KWCPhys363.square]
  have hs := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  have hy : ContinuousOn (KWCPhys363.heightDeriv g) (Set.Ioo (0 : ℝ) 1) := by
    apply continuousOn_pi.mpr
    intro k
    exact (contDiffOn_pi.mp hs k).continuousOn_deriv_of_isOpen isOpen_Ioo (by
      exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hinterior : ∀ x : ℝ, 0 < x → x < 1 →
      ContinuousAt L x ∧ ContinuousAt E x ∧ ContinuousAt D x := by
    intro x hx0 hx1
    have hm : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
    have hc : ContinuousAt (KWCPhys363.extend g) x :=
      hs.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hm)
    have hd : ContinuousAt (KWCPhys363.heightDeriv g) x :=
      hy.continuousAt (isOpen_Ioo.mem_nhds hm)
    have hcS : ContinuousAt (fun h => KWCPhys363.square (KWCPhys363.extend g h)) x := by
      unfold KWCPhys363.square
      exact tendsto_finset_sum _ (fun k _ => ((continuousAt_pi.mp hc) k).norm.pow 2)
    have hdS : ContinuousAt (fun h => KWCPhys363.square (KWCPhys363.heightDeriv g h)) x := by
      unfold KWCPhys363.square
      exact tendsto_finset_sum _ (fun k _ => ((continuousAt_pi.mp hd) k).norm.pow 2)
    have hp : ContinuousAt KWCPhys363.p x := by
      exact continuousAt_const.sub (continuousAt_id.pow 2)
    have hpair : ContinuousAt
        (fun h => (∑ k : Fin 24, starRingEnd ℂ (KWCPhys363.extend g h k) *
          KWCPhys363.heightDeriv g h k).re) x := by
      apply Complex.continuous_re.continuousAt.comp
      exact tendsto_finset_sum _ (fun k _ =>
        ((continuousAt_pi.mp hc) k).star.mul ((continuousAt_pi.mp hd) k))
    refine ⟨?_, hp.mul hdS, ?_⟩
    · exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (by positivity)).add continuousAt_const).mul hcS
    · exact (((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (by positivity)).add continuousAt_const).neg.mul hcS).add
          ((hp.div continuousAt_id hx0.ne').mul hpair)
  have hcontinuous : ContinuousOn L (Set.Icc 0 b) ∧
      ContinuousOn E (Set.Icc 0 b) ∧ ContinuousOn D (Set.Icc 0 b) := by
    have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) b,
        ContinuousAt L x ∧ ContinuousAt E x ∧ ContinuousAt D x := by
      intro x hx
      by_cases hxε : x < ε
      · have heL : L =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          filter_upwards [eventually_lt_nhds hxε] with y hy
          exact (hzero y hy).1
        have heE : E =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          filter_upwards [eventually_lt_nhds hxε] with y hy
          exact (hzero y hy).2.1
        have heD : D =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          filter_upwards [eventually_lt_nhds hxε] with y hy
          exact (hzero y hy).2.2.1
        exact ⟨continuousAt_const.congr_of_eventuallyEq heL,
          continuousAt_const.congr_of_eventuallyEq heE,
          continuousAt_const.congr_of_eventuallyEq heD⟩
      · exact hinterior x (lt_of_lt_of_le hε (le_of_not_gt hxε)) (lt_of_le_of_lt hx.2 hb1)
    exact ⟨fun x hx => (hpoint x hx).1.continuousWithinAt,
      fun x hx => (hpoint x hx).2.1.continuousWithinAt,
      fun x hx => (hpoint x hx).2.2.continuousWithinAt⟩
  have hLi : IntervalIntegrable L MeasureTheory.volume 0 b :=
    hcontinuous.1.intervalIntegrable_of_Icc hb0.le
  have hEi : IntervalIntegrable E MeasureTheory.volume 0 b :=
    hcontinuous.2.1.intervalIntegrable_of_Icc hb0.le
  have hDi : IntervalIntegrable D MeasureTheory.volume 0 b :=
    hcontinuous.2.2.intervalIntegrable_of_Icc hb0.le
  have hΦder : ∀ x ∈ Set.uIcc (0 : ℝ) b, HasDerivAt Φ (D x) x := by
    intro x hx
    rw [Set.uIcc_of_le hb0.le] at hx
    by_cases hx0 : 0 < x
    · exact CPhysDomainHardyPotential120.domain_hardy_potential_hasDerivAt n g hg x hx0
        (lt_of_le_of_lt hx.2 hb1)
    · have hxz : x = 0 := le_antisymm (le_of_not_gt hx0) hx.1
      subst x
      have heΦ : Φ =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds hε] with y hy
        exact (hzero y hy).2.2.2
      rw [(hzero 0 hε).2.2.1]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heΦ
  have hFTC : (∫ x in (0 : ℝ)..b, D x) = Φ b - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hΦder hDi
  have hsq : ∀ v : KWCPhys363.C24, 0 ≤ KWCPhys363.square v := by
    intro v
    exact Finset.sum_nonneg (fun k _ => sq_nonneg ‖v k‖)
  have hpnon : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ KWCPhys363.p x := by
    intro x hx
    dsimp [KWCPhys363.p]
    nlinarith [hx.1, hx.2, hb1]
  have hpointwise : ∀ x ∈ Set.Icc (0 : ℝ) b, L x + D x ≤ E x := by
    intro x hx
    by_cases hx0 : 0 < x
    · have hne : x ≠ 0 := hx0.ne'
      have hcomplete := CPhysWeightedHardyApplicationCtl534.integrand x
        (KWCPhys363.extend g x) (KWCPhys363.heightDeriv g x)
      have hid : E x - L x =
          KWCPhys363.p x * KWCPhys363.square
            (KWCPhys363.heightDeriv g x - ((1 / (2 * x) : ℝ) : ℂ) • KWCPhys363.extend g x)
          + D x := by
        rw [hcomplete]
        dsimp [E, L, D, KWCPhys363.p]
        field_simp [hne]
        <;> ring
      have hn := mul_nonneg (hpnon x hx) (hsq
        (KWCPhys363.heightDeriv g x - ((1 / (2 * x) : ℝ) : ℂ) • KWCPhys363.extend g x))
      have hle : D x ≤ E x - L x := by
        rw [hid]
        exact le_add_of_nonneg_left hn
      calc
        L x + D x ≤ L x + (E x - L x) := add_le_add_left hle _
        _ = E x := by ring
    · have hxz : x = 0 := le_antisymm (le_of_not_gt hx0) hx.1
      subst x
      rw [(hzero 0 hε).1, (hzero 0 hε).2.1, (hzero 0 hε).2.2.1]
      norm_num
  have hmono := intervalIntegral.integral_mono_on hb0.le (hLi.add hDi) hEi hpointwise
  rw [intervalIntegral.integral_add hLi hDi, hFTC, (hzero 0 hε).2.2.2] at hmono
  have hΦnon : 0 ≤ Φ b :=
    mul_nonneg (div_nonneg (hpnon b ⟨hb0.le, le_rfl⟩) (by positivity))
      (hsq (KWCPhys363.extend g b))
  change (∫ h in (0 : ℝ)..b, L h) ≤ ∫ h in (0 : ℝ)..b, E h
  exact le_trans (le_add_of_nonneg_right hΦnon) (by simpa only [sub_zero] using hmono)
end CPhysDomainWeightedHardyWindow120
