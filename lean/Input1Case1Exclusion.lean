import Input1Case1Current
import Input1Case1FluxLimit
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 Input1StepACutoff Input1Case1Current
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace Input1Case1Exclusion

theorem current_cont : Continuous (fun w : ℂ × ℂ => current w.1 w.2) := by
  apply (PiLp.continuous_equiv_symm _ _).comp
  apply continuous_pi
  intro j
  change Continuous (fun w : ℂ × ℂ => ![2*(w.1.re*w.2.im-w.1.im*w.2.re),
    2*(w.1.re*w.2.re+w.1.im*w.2.im), Complex.normSq w.2 - Complex.normSq w.1] j)
  fin_cases j <;> simp <;> fun_prop

theorem mass_cont : Continuous (fun w : ℂ × ℂ => mass w.1 w.2) :=
  (Complex.continuous_normSq.comp continuous_fst).add (Complex.continuous_normSq.comp continuous_snd)

private theorem flux_integrable
    (U Vv : Sphere → ℂ)
    (hardy : Integrable (fun p => mass (U p) (Vv p) / (tau p)^2) area)
    (hJm : AEStronglyMeasurable (fun p => normal p (U p) (Vv p)) area) :
    Integrable (fun p => |normal p (U p) (Vv p)| / tau p) area := by
  let M (p : Sphere) := mass (U p) (Vv p)
  let J (p : Sphere) := normal p (U p) (Vv p)
  have aeupper : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  apply (hardy.const_mul (2 : ℝ)).mono'
    (hJm.norm.aemeasurable.div continuous_tau.aemeasurable).aestronglyMeasurable
  filter_upwards [aeupper] with p hp
  have ht : 0 < tau p := hp
  have htl := (le_abs_self (tau p)).trans (tau_abs_le p)
  have hnon : 0 ≤ |J p| / tau p := div_nonneg (abs_nonneg _) ht.le
  change ‖|J p| / tau p‖ ≤ 2 * (M p / tau p ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  have hab : |J p| ≤ 2 * M p := abs_normal p _ _
  calc
    _ ≤ (2*M p) / tau p := div_le_div_of_nonneg_right hab ht.le
    _ ≤ 2 * (M p / tau p ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht (sq_pos_of_pos ht)]
      have := mul_le_mul_of_nonneg_left
        (show tau p ^ 2 ≤ tau p by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htl)])
        (show 0 ≤ 2*M p from mul_nonneg (by norm_num) (mass_nonneg _ _))
      linarith

private theorem bulk_integrable (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (U Vv : Sphere → ℂ)
    (hardy : Integrable (fun p => mass (U p) (Vv p) / (tau p)^2) area)
    (hFm : AEStronglyMeasurable (fun p => bulk lambda p (U p) (Vv p)) area)
    (hn : ∀ p ∈ upper, 0 ≤ bulk lambda p (U p) (Vv p)) :
    Integrable (fun p => bulk lambda p (U p) (Vv p)) area := by
  let M (p : Sphere) := mass (U p) (Vv p)
  let F (p : Sphere) := bulk lambda p (U p) (Vv p)
  have aeupper : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  apply (hardy.const_mul (13 : ℝ)).mono' hFm
  filter_upwards [aeupper] with p hp
  have ht : 0 < tau p := hp
  have ht1 := (le_abs_self (tau p)).trans (tau_abs_le p)
  have hs : tau p ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ tau p + 1 by linarith)]
  have hw := mul_le_mul_of_nonneg_right (weight_bounds ht ht1).2 (mass_nonneg (U p) (Vv p))
  have hd : |1-lambda| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr := mul_le_mul hd (abs_radial p (U p) (Vv p)) (abs_nonneg _) zero_le_one
  rw [one_mul, ← abs_mul] at hr
  have hneg := (abs_le.mp hr).1
  have hdens : M p ≤ M p / tau p ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    exact mul_le_of_le_one_right (mass_nonneg _ _) hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hn p hp)]
  change weight (tau p) * M p - (1-lambda)*radial p (U p) (Vv p) ≤ 13 * (M p / tau p ^ 2)
  change weight (tau p) * M p ≤ (12 / tau p ^ 2) * M p at hw
  change -(M p) ≤ _ at hneg
  rw [div_mul_eq_mul_div, mul_div_assoc] at hw
  linarith

set_option maxHeartbeats 800000 in
theorem exclude (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (U Vv : Sphere → ℂ) (hU : ContinuousOn U upper) (hV : ContinuousOn Vv upper)
    (hardy : Integrable (fun p => mass (U p) (Vv p) / (tau p)^2) area)
    (hcompact : ∀ e > 0,
      (∫ p, chi e (tau p) * bulk lambda p (U p) (Vv p) ∂area) =
        -(1/2 : ℝ) * ∫ p, deriv (chi e) (tau p) * normal p (U p) (Vv p) ∂area) :
    ∀ p ∈ upper, U p = 0 ∧ Vv p = 0 := by
  let M (p : Sphere) := mass (U p) (Vv p)
  let F (p : Sphere) := bulk lambda p (U p) (Vv p)
  let J (p : Sphere) := normal p (U p) (Vv p)
  have hpair := hU.prodMk hV
  have hcur : ContinuousOn (fun p => current (U p) (Vv p)) upper := current_cont.comp_continuousOn hpair
  have hmass : ContinuousOn M upper := mass_cont.comp_continuousOn hpair
  have hrad : ContinuousOn (fun p => radial p (U p) (Vv p)) upper :=
    hcur.inner continuous_subtype_val.continuousOn
  have hJ : ContinuousOn J upper := ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hcur).sub
    (continuous_tau.continuousOn.mul hrad)
  have hweight : ContinuousOn (fun p => weight (tau p)) upper := by
    unfold weight
    apply ContinuousOn.div
    · exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (continuous_tau.continuousOn.pow 2)))
    · exact continuous_tau.continuousOn.mul (continuousOn_const.add (continuous_tau.continuousOn.pow 2))
    · intro p hp
      have ht : 0 < tau p := hp
      positivity
  have hF : ContinuousOn F upper := (hweight.mul hmass).sub (continuousOn_const.mul hrad)
  have aeupper : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  have hJm : AEStronglyMeasurable J area := hJ.aestronglyMeasurable upper_open.measurableSet
  have hFm : AEStronglyMeasurable F area := hF.aestronglyMeasurable upper_open.measurableSet
  have hJw := flux_integrable U Vv hardy hJm
  have hlower (p : Sphere) (hp : p ∈ upper) : 5/2 * M p ≤ F p := bulk_lower lambda hl hu p hp _ _
  have hn (p : Sphere) (hp : p ∈ upper) : 0 ≤ F p :=
    (mul_nonneg (by norm_num) (mass_nonneg _ _)).trans (hlower p hp)
  have hFi := bulk_integrable lambda hl hu U Vv hardy hFm hn
  have hi := Input1Case1FluxLimit.integral_zero F J hFi hJm hJw hcompact
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (aeupper.mono (fun p hp => hn p hp)) hFi).mp hi
  have hmae : ∀ᵐ p ∂area, M p = 0 := by
    filter_upwards [h0,aeupper] with p hz hp
    change F p = 0 at hz
    have hm : 0 ≤ M p := mass_nonneg _ _
    linarith [hlower p hp]
  let S := {p : Sphere | p ∈ upper ∧ M p ≠ 0}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [upper_open.mem_nhds hp.1, (hmass.continuousAt (upper_open.mem_nhds hp.1)).eventually_ne hp.2] with q hu hq
    exact ⟨hu,hq⟩
  have nullS : area S = 0 := measure_mono_null (fun _ h => h.2) (ae_iff.mp hmae)
  intro p hp
  have hm : M p = 0 := Classical.byContradiction (fun hh =>
    (Input1AreaPositive059.area_pos_of_isOpen S ho ⟨p, show p ∈ S from ⟨hp,hh⟩⟩
      (fun _ h => h.1)).ne' nullS)
  change Complex.normSq (U p) + Complex.normSq (Vv p) = 0 at hm
  exact ⟨Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (U p),Complex.normSq_nonneg (Vv p)]),
    Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (U p),Complex.normSq_nonneg (Vv p)])⟩

end Input1Case1Exclusion
#print axioms Input1Case1Exclusion.exclude
