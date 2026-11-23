import KWPoissonMassOne293
import Consumer161
import C1304
import Consumer164J
import Difference167J
import Main715J
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
noncomputable section
open KWP7Ball459 Set Filter KWPoissonMassOne293
open scoped Topology RealInnerProductSpace
namespace KWJoinComparison311


noncomputable def innerMap : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ

theorem radius_pos {c X : Space} (hne : X ≠ c) : 0 < ‖X-c‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hne)

theorem radius_deriv {c X : Space} (hne : X ≠ c) :
    HasFDerivAt (fun Z : Space => ‖Z-c‖)
      (‖X-c‖⁻¹ • innerSL ℝ (X-c)) X := by
  have hsq := ((hasFDerivAt_id X).sub_const c).norm_sq
  have h := hsq.sqrt (pow_ne_zero 2 (radius_pos hne).ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1 <;> ext V
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  field_simp
  <;> ring

theorem reciprocal_deriv {c X : Space} (hne : X ≠ c) :
    HasFDerivAt (fun Z : Space => 1 / ‖Z-c‖)
      ((-(‖X-c‖^3)⁻¹) • innerSL ℝ (X-c)) X := by
  have h := (hasDerivAt_inv (radius_pos hne).ne').comp_hasFDerivAt X (radius_deriv hne)
  simp only [one_div]
  convert h using 1 <;> ext V
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

theorem reciprocal_regular {c X : Space} (hne : X ≠ c) :
    ContDiffAt ℝ 2 (fun Z : Space => 1 / ‖Z-c‖) X := by
  exact contDiffAt_const.div
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hne))
    (radius_pos hne).ne'

theorem reciprocal_coefficient_deriv {c X : Space} (hne : X ≠ c) :
    HasFDerivAt (fun Z : Space => -(‖Z-c‖^3)⁻¹)
      ((3 / ‖X-c‖^5) • innerSL ℝ (X-c)) X := by
  have h := HasDerivAt.neg (((hasDerivAt_id ‖X-c‖).pow 3).inv
    (pow_ne_zero 3 (radius_pos hne).ne'))
  have hcomp := h.comp_hasFDerivAt X (radius_deriv hne)
  convert hcomp using 1 <;> ext V
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [(radius_pos hne).ne']
  <;> ring

theorem reciprocal_second {c X : Space} (hne : X ≠ c) :
    fderiv ℝ (fderiv ℝ (fun Z : Space => 1 / ‖Z-c‖)) X =
      (-(‖X-c‖^3)⁻¹) • innerMap +
      ((3 / ‖X-c‖^5) • innerSL ℝ (X-c)).smulRight (innerSL ℝ (X-c)) := by
  have hlin : HasFDerivAt (fun Z : Space => innerSL ℝ (Z-c))
      innerMap X := by
    convert innerMap.hasFDerivAt.comp X ((hasFDerivAt_id X).sub_const c) using 1
  have h := (reciprocal_coefficient_deriv hne).smul hlin
  have he : fderiv ℝ (fun Z : Space => 1 / ‖Z-c‖) =ᶠ[𝓝 X]
      (fun Z : Space => (-(‖Z-c‖^3)⁻¹) • innerSL ℝ (Z-c)) := by
    filter_upwards [eventually_ne_nhds hne] with Z hZ
    exact (reciprocal_deriv hZ).fderiv
  exact (h.congr_of_eventuallyEq he).fderiv

theorem reciprocal_lap {c X : Space} (hne : X ≠ c) :
    lap (fun Z : Space => 1 / ‖Z-c‖) X = 0 := by
  have hsum : ∑ i : Fin 3, (X-c) i ^ 2 = ‖X-c‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (X-c)).symm
  unfold lap
  rw [reciprocal_second hne]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerMap, innerSL_apply, axis,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply, if_pos rfl, smul_eq_mul, one_mul, mul_one,
    RCLike.conj_to_real]
  simp_rw [mul_assoc, ← sq]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rw [hsum]
  field_simp [(radius_pos hne).ne']
  <;> ring


noncomputable def upperBall (c : Space) (a : ℝ) : Set Space :=
  {X | 0 < X 2 ∧ ‖X-c‖ < a}

theorem upperBall_open (c : Space) (a : ℝ) : IsOpen (upperBall c a) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem upperBall_ne_center {c X : Space} {a : ℝ} (hc : c 2 = 0)
    (hX : X ∈ upperBall c a) : X ≠ c := by
  intro he
  have := hX.1
  rw [he, hc] at this
  exact lt_irrefl _ this

theorem upperBall_closure_bounds {c X : Space} {a : ℝ}
    (hX : X ∈ closure (upperBall c a)) : 0 ≤ X 2 ∧ ‖X-c‖ ≤ a := by
  apply closure_minimal (t := {Z : Space | 0 ≤ Z 2 ∧ ‖Z-c‖ ≤ a}) _ _ hX
  · intro Z hZ
    exact ⟨hZ.1.le, hZ.2.le⟩
  · exact (isClosed_le continuous_const (EuclideanSpace.proj 2).continuous).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

theorem barrier_boundary
    (c : Space) (a A B eta : ℝ) (hc : c 2 = 0) (hB : 0 ≤ B) (heta : 0 < eta)
    (h w : Space → ℝ)
    (hnonneg : ∀ X ∈ upperBall c a, 0 ≤ h X)
    (hbnd : ∀ X ∈ upperBall c a, |w X| ≤ B)
    (hflat : ∀ xi : Space, xi 2 = 0 → 0 < ‖xi-c‖ → ‖xi-c‖ ≤ a →
      Tendsto w (𝓝[upperBall c a] xi) (𝓝 0))
    (hcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = a → ∀ e : ℝ, 0 < e →
      ∀ᶠ X in 𝓝[upperBall c a] xi, |w X| ≤ A+e)
    (hhcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = a →
      Tendsto h (𝓝[upperBall c a] xi) (𝓝 A)) :
    ∀ xi ∈ closure (upperBall c a) \ upperBall c a, ∀ e : ℝ, 0 < e →
      ∀ᶠ X in 𝓝[upperBall c a] xi, w X-h X-eta/‖X-c‖ < e := by
  intro xi hxi e he
  have hm : ∀ᶠ X in 𝓝[upperBall c a] xi, X ∈ upperBall c a := self_mem_nhdsWithin
  by_cases hcenter : xi = c
  · have hsmall : ∀ᶠ X in 𝓝[upperBall c a] xi, ‖X-c‖ < eta/(B+1) := by
      have hcont : Tendsto (fun X : Space => ‖X-c‖) (𝓝[upperBall c a] xi) (𝓝 0) := by
        simpa [hcenter] using
          ((show Continuous (fun X : Space => ‖X-c‖) from
            (continuous_id.sub continuous_const).norm).continuousAt (x := xi)).mono_left
              (nhdsWithin_le_nhds (s := upperBall c a))
      exact hcont.eventually (gt_mem_nhds (div_pos heta (by linarith)))
    filter_upwards [hm, hsmall] with X hX hsmallX
    have hR := radius_pos (upperBall_ne_center hc hX)
    have hmul : ‖X-c‖ * (B+1) < eta := (lt_div_iff₀ (by linarith)).mp hsmallX
    have hbig : B < eta/‖X-c‖ := (lt_div_iff₀ hR).mpr (by nlinarith)
    have hw := (le_abs_self (w X)).trans (hbnd X hX)
    have hh := hnonneg X hX
    linarith
  · have hb := upperBall_closure_bounds hxi.1
    by_cases hzero : xi 2 = 0
    · have hwlim := hflat xi hzero (radius_pos hcenter) hb.2
      have hsmall : ∀ᶠ X in 𝓝[upperBall c a] xi, w X < e :=
        hwlim.eventually (gt_mem_nhds he)
      filter_upwards [hm, hsmall] with X hX hwX
      have hh := hnonneg X hX
      have hr := div_pos heta (radius_pos (upperBall_ne_center hc hX))
      linarith
    · have hy : 0 < xi 2 := lt_of_le_of_ne hb.1 (Ne.symm hzero)
      have hR : ‖xi-c‖ = a := by
        exact le_antisymm hb.2 (le_of_not_gt (fun hlt => hxi.2 ⟨hy, hlt⟩))
      have hwlim := hcap xi hy hR (e/3) (by linarith)
      have hhlim : ∀ᶠ X in 𝓝[upperBall c a] xi, A-e/3 < h X :=
        (hhcap xi hy hR).eventually (lt_mem_nhds (by linarith))
      filter_upwards [hm, hwlim, hhlim] with X hX hwX hhX
      have hw := le_abs_self (w X)
      have hr := div_pos heta (radius_pos (upperBall_ne_center hc hX))
      linarith


theorem lap_sub {f g : Space → ℝ} {X : Space}
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    lap (fun Z => f Z-g Z) X = lap f X-lap g X := by
  have he : (fun Z => f Z-g Z) = (fun Z => f Z + (-1)*g Z) := by
    funext Z
    ring
  rw [he, lap_add hf (contDiffAt_const.mul hg), lap_smul (-1) hg]
  ring

theorem signed_compare
    (c : Space) (a A B eta : ℝ) (ha : 0 < a) (hc : c 2 = 0)
    (hB : 0 ≤ B) (heta : 0 < eta) (h w : Space → ℝ)
    (hreg : ContDiffOn ℝ 2 h (upperBall c a))
    (hharm : ∀ X ∈ upperBall c a, lap h X = 0)
    (hnonneg : ∀ X ∈ upperBall c a, 0 ≤ h X)
    (wreg : ContDiffOn ℝ 2 w (upperBall c a))
    (hbnd : ∀ X ∈ upperBall c a, |w X| ≤ B)
    (hflat : ∀ xi : Space, xi 2 = 0 → 0 < ‖xi-c‖ → ‖xi-c‖ ≤ a →
      Tendsto w (𝓝[upperBall c a] xi) (𝓝 0))
    (hcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = a → ∀ e : ℝ, 0 < e →
      ∀ᶠ X in 𝓝[upperBall c a] xi, |w X| ≤ A+e)
    (hhcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = a →
      Tendsto h (𝓝[upperBall c a] xi) (𝓝 A))
    (hsign : ∀ X ∈ upperBall c a, 0 < w X → 0 ≤ lap w X) :
    ∀ X ∈ upperBall c a, w X-h X-eta/‖X-c‖ ≤ 0 := by
  let s : Space → ℝ := fun X => w X-h X-eta/‖X-c‖
  have hU := upperBall_open c a
  have hrec : ContDiffOn ℝ 2 (fun X : Space => 1/‖X-c‖) (upperBall c a) :=
    fun X hX => (reciprocal_regular (upperBall_ne_center hc hX)).contDiffWithinAt
  have hetarec : (fun X : Space => eta/‖X-c‖) = (fun X => eta*(1/‖X-c‖)) := by
    funext X
    ring
  have hsreg : ContDiffOn ℝ 2 s (upperBall c a) := by
    dsimp [s]
    simpa only [div_eq_mul_inv, one_mul] using
      (wreg.sub hreg).sub ((show ContDiffOn ℝ 2 (fun _ : Space => eta)
        (upperBall c a) from contDiffOn_const).mul hrec)
  apply weak_compare (upperBall c a) hU c a ha (fun X hX => hX.2) s hsreg
  · intro X hX hsX
    have hr := div_pos heta (radius_pos (upperBall_ne_center hc hX))
    have hh := hnonneg X hX
    have hw : 0 < w X := by dsimp [s] at hsX; linarith
    have wX := (wreg X hX).contDiffAt (hU.mem_nhds hX)
    have hXreg := (hreg X hX).contDiffAt (hU.mem_nhds hX)
    have rX := reciprocal_regular (upperBall_ne_center hc hX)
    have hl : lap s X = lap w X := by
      dsimp [s]
      have he : (fun Z => w Z-h Z-eta/‖Z-c‖) =
          (fun Z => w Z-h Z-eta*(1/‖Z-c‖)) := by funext Z; ring
      rw [he, lap_sub (wX.sub hXreg) (contDiffAt_const.mul rX),
        lap_sub wX hXreg, lap_smul eta rX, hharm X hX,
        reciprocal_lap (upperBall_ne_center hc hX)]
      ring
    rw [hl]
    exact hsign X hX hw
  · exact barrier_boundary c a A B eta hc hB heta h w hnonneg hbnd hflat hcap hhcap

theorem le_of_all_barriers (u H R : ℝ) (hR : 0 < R)
    (hb : ∀ eta : ℝ, 0 < eta → u-H-eta/R ≤ 0) : u ≤ H := by
  by_contra hn
  have hp : 0 < u-H := sub_pos.mpr (lt_of_not_ge hn)
  have hh := hb ((u-H)*R/2) (by positivity)
  have he : ((u-H)*R/2)/R = (u-H)/2 := by field_simp [hR.ne']; ring
  rw [he] at hh
  linarith

-- Literal generic C3: h is regular and harmonic on the FULL Euclidean ball.
theorem contract_C3
    (c : Space) (a A B : ℝ) (ha : 0 < a) (hc : c 2 = 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h w : Space → ℝ)
    (hreg : ContDiffOn ℝ 2 h (Metric.ball c a))
    (hharm : ∀ X ∈ Metric.ball c a, lap h X = 0)
    (hnonneg : ∀ X ∈ upperBall c a, 0 ≤ h X)
    (hhcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = a →
      Tendsto h (𝓝[Metric.ball c a] xi) (𝓝 A))
    (wreg : ContDiffOn ℝ 2 w (upperBall c a))
    (hbnd : ∀ X ∈ upperBall c a, |w X| ≤ B)
    (hflat : ∀ xi : Space, xi 2 = 0 → 0 < ‖xi-c‖ → ‖xi-c‖ ≤ a →
      Tendsto w (𝓝[upperBall c a] xi) (𝓝 0))
    (hcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = a → ∀ e : ℝ, 0 < e →
      ∀ᶠ X in 𝓝[upperBall c a] xi, |w X| ≤ A+e)
    (hsign : ∀ X ∈ upperBall c a,
      (0 < w X → 0 ≤ lap w X) ∧
      (w X < 0 → 0 ≤ lap (fun Z => -w Z) X)) :
    (∀ eta : ℝ, 0 < eta → ∀ X ∈ upperBall c a,
      w X-h X-eta/‖X-c‖ ≤ 0 ∧ -w X-h X-eta/‖X-c‖ ≤ 0) ∧
    (∀ X ∈ upperBall c a, |w X| ≤ h X) := by
  have hsub : upperBall c a ⊆ Metric.ball c a := by
    intro X hX
    simpa only [Metric.mem_ball, dist_eq_norm] using hX.2
  have hcap' := fun xi hy hR => (hhcap xi hy hR).mono_left (nhdsWithin_mono xi hsub)
  have hp := fun eta heta => signed_compare c a A B eta ha hc hB heta h w
    (hreg.mono hsub) (fun X hX => hharm X (hsub hX)) hnonneg wreg hbnd hflat hcap hcap'
    (fun X hX => (hsign X hX).1)
  have hn := fun eta heta => signed_compare c a A B eta ha hc hB heta h (fun X => -w X)
    (hreg.mono hsub) (fun X hX => hharm X (hsub hX)) hnonneg wreg.neg
    (by simpa only [abs_neg] using hbnd)
    (fun xi hy hR ha' => by simpa only [neg_zero] using (hflat xi hy hR ha').neg)
    (by simpa only [abs_neg] using hcap) hcap'
    (fun X hX hw => (hsign X hX).2 (neg_pos.mp hw))
  refine ⟨fun eta heta X hX => ⟨hp eta heta X hX, hn eta heta X hX⟩, ?_⟩
  intro X hX
  apply abs_le.mpr
  have hR := radius_pos (upperBall_ne_center hc hX)
  constructor
  · have := le_of_all_barriers (-w X) (h X) ‖X-c‖ hR (fun eta heta => hn eta heta X hX)
    linarith
  · exact le_of_all_barriers (w X) (h X) ‖X-c‖ hR (fun eta heta => hp eta heta X hX)


end KWJoinComparison311
