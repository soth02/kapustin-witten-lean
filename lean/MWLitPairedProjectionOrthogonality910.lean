import MWLitSpModeContract784
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option autoImplicit false
open Set MeasureTheory
namespace MWLitPairedProjectionOrthogonality910

noncomputable section

/-- The 1D interval `(-3, 3)` has finite Lebesgue volume. -/
theorem volume_Ioo_neg3_3_lt_top : volume (Set.Ioo (-3 : ℝ) 3) < ⊤ := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

instance instFactVolumeIooNeg33LtTop : Fact (volume (Set.Ioo (-3 : ℝ) 3) < ⊤) :=
  ⟨volume_Ioo_neg3_3_lt_top⟩

/-- The 3D period-six cell `B = (-3, 3)³` has finite Lebesgue volume. -/
theorem volume_box_lt_top :
    volume (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) < ⊤ := by
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top (fun _ _ => volume_Ioo_neg3_3_lt_top)

instance instFactVolumeBoxLtTop :
    Fact (volume (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) < ⊤) :=
  ⟨volume_box_lt_top⟩

/-- Tangential coordinate projection of `cellPoint`. -/
theorem cellPoint_castSucc (s : Fin 3 → ℝ) (y : ℝ) (j : Fin 3) :
    MWLitSpModeContract784.cellPoint s y j.castSucc = s j := by
  simp [MWLitSpModeContract784.cellPoint, j.isLt]

/-- Height coordinate projection of `cellPoint`. -/
theorem cellPoint_three (s : Fin 3 → ℝ) (y : ℝ) :
    MWLitSpModeContract784.cellPoint s y 3 = y := rfl

/-- Pointwise bound `|modeKernel k u| ≤ 2` for every mode label `k` and tangential point `u`. -/
theorem abs_modeKernel_le_two (k : Fin 3 → ℤ) (u : Fin 3 → ℝ) :
    |MWLitSpModeContract784.modeKernel k u| ≤ 2 := by
  unfold MWLitSpModeContract784.modeKernel
  split_ifs
  · norm_num
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one (∑ j : Fin 3, MWLitSpModeContract784.xi k j * u j)]

/-- Continuity of `modeKernel k`. -/
theorem continuous_modeKernel (k : Fin 3 → ℤ) :
    Continuous (MWLitSpModeContract784.modeKernel k) := by
  unfold MWLitSpModeContract784.modeKernel
  split_ifs
  · exact continuous_const
  · refine continuous_const.mul (Real.continuous_cos.comp ?_)
    exact continuous_finset_sum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j))

/-- Any continuous bounded real-valued function on a Borel space is integrable with respect to a finite measure. -/
theorem integrable_of_continuous_bdd {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μX : Measure X} [IsFiniteMeasure μX]
    {f : X → ℝ} {M : ℝ} (hc : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) :
    Integrable f μX :=
  (integrable_const M).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- Lemma A (one-coordinate period-six cosine moment):
`∫_{-3}^3 cos(c + (π/3) k u) du = 6 cos c` if `k = 0`, and `0` if `k ≠ 0`. -/
theorem integral_cos_period6 (k : ℤ) (c : ℝ) :
    (∫ u in Set.Ioo (-3 : ℝ) 3, Real.cos (c + (Real.pi / 3) * (k : ℝ) * u)) =
      if k = 0 then 6 * Real.cos c else 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · set ω : ℝ := (Real.pi / 3) * (k : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero (div_ne_zero Real.pi_ne_zero (by norm_num))
      (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ u ∈ Set.uIcc (-3 : ℝ) 3,
        HasDerivAt (fun x : ℝ => Real.sin (c + ω * x) / ω) (Real.cos (c + ω * u)) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => c + ω * x) ω u := by
        simpa only [mul_one, zero_add] using ((hasDerivAt_id u).const_mul ω).const_add c
      have hd2 : HasDerivAt (fun x : ℝ => Real.sin (c + ω * x)) (Real.cos (c + ω * u) * ω) u :=
        hd1.sin
      simpa only [mul_div_cancel_right₀ _ hω] using hd2.div_const ω
    have hint : IntervalIntegrable (fun u : ℝ => Real.cos (c + ω * u)) volume (-3) 3 :=
      (Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable (-3) 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : c + ω * 3 = (c + ω * (-3)) + (k : ℝ) * (2 * Real.pi) := by
      dsimp [ω]; ring
    rw [hper, Real.sin_add_int_mul_two_pi, sub_self]

/-- Coordinate decomposition of the 3D box integral for continuous bounded scalar integrands. -/
theorem integral_box_eq_iterated {G : (Fin 3 → ℝ) → ℝ} {M : ℝ}
    (hG : Continuous G) (hb : ∀ t, ‖G t‖ ≤ M) :
    (∫ t in Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3), G t) =
      ∫ t0 in Set.Ioo (-3 : ℝ) 3,
        ∫ t1 in Set.Ioo (-3 : ℝ) 3,
          ∫ t2 in Set.Ioo (-3 : ℝ) 3,
            G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
              (t0, (@MeasurableEquiv.finTwoArrow ℝ _).symm (t1, t2))) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (-3 : ℝ) 3)
  let e3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  let e2 := (@MeasurableEquiv.finTwoArrow ℝ _).symm
  have he3_cont : Continuous e3 := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
  have he2_cont : Continuous e2 := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hrestrict :
      (volume : Measure (Fin 3 → ℝ)).restrict
        (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) =
        Measure.pi (fun _ : Fin 3 => ν) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hrestrict]
  have mp3 : MeasurePreserving e3 (ν.prod (Measure.pi (fun _ : Fin 2 => ν)))
      (Measure.pi (fun _ : Fin 3 => ν)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0).symm
  have mp2 : MeasurePreserving e2 (ν.prod ν) (Measure.pi (fun _ : Fin 2 => ν)) :=
    (measurePreserving_finTwoArrow ν).symm
  rw [← mp3.integral_comp e3.measurableEmbedding G]
  have hint3 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => G (e3 p))
      (ν.prod (Measure.pi (fun _ : Fin 2 => ν))) :=
    integrable_of_continuous_bdd (hG.comp he3_cont) (fun p => hb (e3 p))
  rw [integral_prod _ hint3]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t0 => ?_))
  dsimp only
  rw [← mp2.integral_comp e2.measurableEmbedding (fun u : Fin 2 → ℝ => G (e3 (t0, u)))]
  have hint2 : Integrable (fun q : ℝ × ℝ => G (e3 (t0, e2 q))) (ν.prod ν) :=
    integrable_of_continuous_bdd
      (hG.comp (he3_cont.comp (continuous_const.prodMk he2_cont)))
      (fun q => hb (e3 (t0, e2 q)))
  exact integral_prod _ hint2

/-- Lemma B (3D box cosine moment):
`∫_B cos(c + ∑_j xi q j * t_j) dt = 216 cos c` if `q = 0`, and `0` if `q ≠ 0`. -/
theorem integral_cos_box (q : Fin 3 → ℤ) (c : ℝ) :
    (∫ t in Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3),
      Real.cos (c + ∑ j : Fin 3, MWLitSpModeContract784.xi q j * t j)) =
      if q = 0 then 216 * Real.cos c else 0 := by
  have hG_cont : Continuous (fun t : Fin 3 → ℝ =>
      Real.cos (c + ∑ j : Fin 3, MWLitSpModeContract784.xi q j * t j)) :=
    Real.continuous_cos.comp (continuous_const.add
      (continuous_finset_sum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j))))
  have hG_bdd : ∀ t : Fin 3 → ℝ,
      ‖Real.cos (c + ∑ j : Fin 3, MWLitSpModeContract784.xi q j * t j)‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [integral_box_eq_iterated hG_cont hG_bdd]
  have hsum : ∀ t0 t1 t2 : ℝ,
      c + (∑ j : Fin 3, MWLitSpModeContract784.xi q j *
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
          (t0, (@MeasurableEquiv.finTwoArrow ℝ _).symm (t1, t2)) j)) =
      (c + MWLitSpModeContract784.xi q 0 * t0 + MWLitSpModeContract784.xi q 1 * t1) +
        (Real.pi / 3) * (q 2 : ℝ) * t2 := by
    intro t0 t1 t2
    rw [Fin.sum_univ_three]
    change c + (MWLitSpModeContract784.xi q 0 * t0 + MWLitSpModeContract784.xi q 1 * t1 +
      MWLitSpModeContract784.xi q 2 * t2) = _
    unfold MWLitSpModeContract784.xi
    ring
  simp_rw [hsum, integral_cos_period6]
  by_cases hq2 : q 2 = 0
  · simp_rw [if_pos hq2, integral_const_mul]
    have hsum1 : ∀ t0 t1 : ℝ,
        c + MWLitSpModeContract784.xi q 0 * t0 + MWLitSpModeContract784.xi q 1 * t1 =
        (c + MWLitSpModeContract784.xi q 0 * t0) + (Real.pi / 3) * (q 1 : ℝ) * t1 := by
      intro t0 t1
      unfold MWLitSpModeContract784.xi
      ring
    simp_rw [hsum1, integral_cos_period6]
    by_cases hq1 : q 1 = 0
    · simp_rw [if_pos hq1, integral_const_mul]
      have hsum0 : ∀ t0 : ℝ,
          c + MWLitSpModeContract784.xi q 0 * t0 = c + (Real.pi / 3) * (q 0 : ℝ) * t0 := by
        intro t0
        unfold MWLitSpModeContract784.xi
        ring
      simp_rw [hsum0, integral_cos_period6]
      by_cases hq0 : q 0 = 0
      · have hq : q = 0 := by
          funext j
          fin_cases j
          · exact hq0
          · exact hq1
          · exact hq2
        rw [if_pos hq0, if_pos hq]
        ring
      · have hq : q ≠ 0 := fun h => hq0 (congrFun h 0)
        rw [if_neg hq0, if_neg hq]
        ring
    · have hq : q ≠ 0 := fun h => hq1 (congrFun h 1)
      simp only [if_neg hq1, integral_zero, mul_zero, if_neg hq]
  · have hq : q ≠ 0 := fun h => hq2 (congrFun h 2)
    simp only [if_neg hq2, integral_zero, if_neg hq]

/-- Product-to-sum identity for `2 cos A * 2 cos B`. -/
theorem two_cos_mul_two_cos (A B : ℝ) :
    2 * Real.cos A * (2 * Real.cos B) = 2 * Real.cos (A + B) + 2 * Real.cos (A - B) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- Nonzero integer vectors in `Fin 3 → ℤ` cannot equal their own negation (`ℤ³` is 2-torsion-free). -/
theorem ne_neg_self_of_ne_zero {n : Fin 3 → ℤ} (hn : n ≠ 0) : n ≠ -n := by
  intro h
  apply hn
  funext j
  have hj : n j = -(n j) := congrFun h j
  change n j = 0
  omega

/-- Lemma C (convolution of `modeKernel m` and `modeKernel n` over the period-six cell `B`). -/
theorem modeKernel_conv (m n : Fin 3 → ℤ) (x s : Fin 3 → ℝ) :
    (∫ t in Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3),
      MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
        MWLitSpModeContract784.modeKernel n (fun j => t j - s j)) =
      if m = n ∨ m = -n then
        216 * MWLitSpModeContract784.modeKernel n (fun j => x j - s j)
      else 0 := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · subst hm; subst hn
      have hcond : (0 : Fin 3 → ℤ) = 0 ∨ (0 : Fin 3 → ℤ) = -0 := Or.inl rfl
      rw [if_pos hcond]
      have h1 : ∀ t : Fin 3 → ℝ,
          MWLitSpModeContract784.modeKernel 0 (fun j => x j - t j) *
            MWLitSpModeContract784.modeKernel 0 (fun j => t j - s j) =
          Real.cos (0 + ∑ j : Fin 3, MWLitSpModeContract784.xi 0 j * t j) := by
        intro t
        simp [MWLitSpModeContract784.modeKernel, MWLitSpModeContract784.xi]
      simp_rw [h1]
      rw [integral_cos_box 0 0, if_pos rfl]
      simp [MWLitSpModeContract784.modeKernel]
    · subst hm
      have hcond : ¬ ((0 : Fin 3 → ℤ) = n ∨ (0 : Fin 3 → ℤ) = -n) := by
        rintro (h | h)
        · exact hn h.symm
        · exact hn (neg_eq_zero.mp h.symm)
      rw [if_neg hcond]
      have h1 : ∀ t : Fin 3 → ℝ,
          MWLitSpModeContract784.modeKernel 0 (fun j => x j - t j) *
            MWLitSpModeContract784.modeKernel n (fun j => t j - s j) =
          2 * Real.cos ((-∑ j : Fin 3, MWLitSpModeContract784.xi n j * s j) +
            ∑ j : Fin 3, MWLitSpModeContract784.xi n j * t j) := by
        intro t
        unfold MWLitSpModeContract784.modeKernel
        rw [if_pos rfl, if_neg hn, one_mul]
        congr 1
        congr 1
        rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        ring
      simp_rw [h1, integral_const_mul, integral_cos_box, if_neg hn, mul_zero]
  · by_cases hn : n = 0
    · subst hn
      have hcond : ¬ (m = 0 ∨ m = -0) := by
        rintro (h | h)
        · exact hm h
        · rw [neg_zero] at h; exact hm h
      rw [if_neg hcond]
      have h1 : ∀ t : Fin 3 → ℝ,
          MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
            MWLitSpModeContract784.modeKernel 0 (fun j => t j - s j) =
          2 * Real.cos ((∑ j : Fin 3, MWLitSpModeContract784.xi m j * x j) +
            ∑ j : Fin 3, MWLitSpModeContract784.xi (-m) j * t j) := by
        intro t
        unfold MWLitSpModeContract784.modeKernel
        rw [if_neg hm, if_pos rfl, mul_one]
        congr 1
        congr 1
        rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        unfold MWLitSpModeContract784.xi
        simp only [Pi.neg_apply, Int.cast_neg]
        ring
      have hnm : -m ≠ 0 := neg_ne_zero.mpr hm
      simp_rw [h1, integral_const_mul, integral_cos_box, if_neg hnm, mul_zero]
    · set c₁ : ℝ := ∑ j : Fin 3, (MWLitSpModeContract784.xi m j * x j - MWLitSpModeContract784.xi n j * s j)
      set c₂ : ℝ := ∑ j : Fin 3, (MWLitSpModeContract784.xi m j * x j + MWLitSpModeContract784.xi n j * s j)
      have hprod : ∀ t : Fin 3 → ℝ,
          MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
            MWLitSpModeContract784.modeKernel n (fun j => t j - s j) =
          2 * Real.cos (c₁ + ∑ j : Fin 3, MWLitSpModeContract784.xi (n - m) j * t j) +
            2 * Real.cos (c₂ + ∑ j : Fin 3, MWLitSpModeContract784.xi (-(m + n)) j * t j) := by
        intro t
        simp only [MWLitSpModeContract784.modeKernel, if_neg hm, if_neg hn]
        rw [two_cos_mul_two_cos]
        congr 2
        · congr 1
          dsimp [c₁]
          rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          unfold MWLitSpModeContract784.xi
          simp only [Pi.sub_apply, Int.cast_sub]
          ring
        · congr 1
          dsimp [c₂]
          rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          unfold MWLitSpModeContract784.xi
          simp only [Pi.neg_apply, Pi.add_apply, Int.cast_neg, Int.cast_add]
          ring
      simp_rw [hprod]
      have hint1 : IntegrableOn
          (fun t : Fin 3 → ℝ => 2 * Real.cos (c₁ + ∑ j : Fin 3, MWLitSpModeContract784.xi (n - m) j * t j))
          (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) volume := by
        refine integrable_of_continuous_bdd (M := 2) ?_ ?_
        · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.add
            (continuous_finset_sum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j)))))
        · intro t
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [Real.abs_cos_le_one (c₁ + ∑ j : Fin 3, MWLitSpModeContract784.xi (n - m) j * t j)]
      have hint2 : IntegrableOn
          (fun t : Fin 3 → ℝ => 2 * Real.cos (c₂ + ∑ j : Fin 3, MWLitSpModeContract784.xi (-(m + n)) j * t j))
          (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) volume := by
        refine integrable_of_continuous_bdd (M := 2) ?_ ?_
        · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.add
            (continuous_finset_sum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j)))))
        · intro t
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [Real.abs_cos_le_one (c₂ + ∑ j : Fin 3, MWLitSpModeContract784.xi (-(m + n)) j * t j)]
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        integral_cos_box (n - m) c₁, integral_cos_box (-(m + n)) c₂]
      by_cases hmn : m = n
      · subst hmn
        have hsub : m - m = 0 := sub_self m
        have hadd : -(m + m) ≠ 0 := by
          rw [neg_ne_zero]
          intro h2
          exact ne_neg_self_of_ne_zero hm (eq_neg_of_add_eq_zero_left h2)
        have hc1 : c₁ = ∑ j : Fin 3, MWLitSpModeContract784.xi m j * (x j - s j) := by
          dsimp [c₁]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [if_pos hsub, if_neg hadd, if_pos (Or.inl rfl), hc1]
        simp only [MWLitSpModeContract784.modeKernel, if_neg hm]
        ring
      · by_cases hmn_neg : m = -n
        · subst hmn_neg
          have hsub : n - (-n) ≠ 0 := by
            intro h2
            exact hmn (sub_eq_zero.mp h2).symm
          have hadd : -(-n + n) = 0 := by simp
          have hc2 : Real.cos c₂ = Real.cos (∑ j : Fin 3, MWLitSpModeContract784.xi n j * (x j - s j)) := by
            have hc2_eq : c₂ = -(∑ j : Fin 3, MWLitSpModeContract784.xi n j * (x j - s j)) := by
              dsimp [c₂]
              rw [Fin.sum_univ_three, Fin.sum_univ_three]
              unfold MWLitSpModeContract784.xi
              simp only [Pi.neg_apply, Int.cast_neg]
              ring
            rw [hc2_eq, Real.cos_neg]
          rw [if_neg hsub, if_pos hadd, if_pos (Or.inr rfl), hc2]
          simp only [MWLitSpModeContract784.modeKernel, if_neg hn]
          ring
        · have hsub : n - m ≠ 0 := fun h2 => hmn (sub_eq_zero.mp h2).symm
          have hadd : -(m + n) ≠ 0 := by
            rw [neg_ne_zero]
            intro h2
            exact hmn_neg (eq_neg_of_add_eq_zero_left h2)
          have hcond : ¬ (m = n ∨ m = -n) := not_or.mpr ⟨hmn, hmn_neg⟩
          rw [if_neg hsub, if_neg hadd, if_neg hcond]
          ring

/-- Genuine product integrability of the double-projection integrand on `B × B`. -/
theorem product_integrable
    (m n : Fin 3 → ℤ) (x : Fin 3 → ℝ)
    (f : (Fin 3 → ℝ) → KWFmu370.St)
    (hf : IntegrableOn f (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) volume) :
    let μ := volume.restrict (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3))
    Integrable
      (Function.uncurry (fun t s : Fin 3 → ℝ =>
        (MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
          MWLitSpModeContract784.modeKernel n (fun j => t j - s j)) • f s))
      (μ.prod μ) := by
  intro μ
  have hf_int : Integrable f μ := hf
  have hdom : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (4 : ℝ) * ‖f z.2‖) (μ.prod μ) :=
    (integrable_const (4 : ℝ)).mul_prod hf_int.norm
  have hcont_k : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      MWLitSpModeContract784.modeKernel m (fun j => x j - z.1 j) *
        MWLitSpModeContract784.modeKernel n (fun j => z.1 j - z.2 j)) := by
    refine ((continuous_modeKernel m).comp ?_).mul ((continuous_modeKernel n).comp ?_)
    · exact continuous_pi (fun j => continuous_const.sub ((continuous_apply j).comp continuous_fst))
    · exact continuous_pi (fun j =>
        ((continuous_apply j).comp continuous_fst).sub ((continuous_apply j).comp continuous_snd))
  have hmeas : AEStronglyMeasurable
      (Function.uncurry (fun t s : Fin 3 → ℝ =>
        (MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
          MWLitSpModeContract784.modeKernel n (fun j => t j - s j)) • f s))
      (μ.prod μ) :=
    hcont_k.aestronglyMeasurable.smul hf_int.aestronglyMeasurable.snd
  refine hdom.mono' hmeas (Filter.Eventually.of_forall (fun z => ?_))
  change ‖(MWLitSpModeContract784.modeKernel m (fun j => x j - z.1 j) *
    MWLitSpModeContract784.modeKernel n (fun j => z.1 j - z.2 j)) • f z.2‖ ≤ 4 * ‖f z.2‖
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have hm_le : |MWLitSpModeContract784.modeKernel m (fun j => x j - z.1 j)| ≤ 2 :=
    abs_modeKernel_le_two m _
  have hn_le : |MWLitSpModeContract784.modeKernel n (fun j => z.1 j - z.2 j)| ≤ 2 :=
    abs_modeKernel_le_two n _
  have hprod_le :
      |MWLitSpModeContract784.modeKernel m (fun j => x j - z.1 j)| *
        |MWLitSpModeContract784.modeKernel n (fun j => z.1 j - z.2 j)| ≤ 4 := by
    nlinarith [abs_nonneg (MWLitSpModeContract784.modeKernel m (fun j => x j - z.1 j)),
      abs_nonneg (MWLitSpModeContract784.modeKernel n (fun j => z.1 j - z.2 j))]
  exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg (f z.2))

theorem modeProj_orth
    (m n : Fin 3 → ℤ)
    (h : KWTargetPerturbation.Point → KWFmu370.St)
    (hint : ∀ y ∈ Set.Ioo (0 : ℝ) 4,
      IntegrableOn (fun s : Fin 3 → ℝ =>
        h (MWLitSpModeContract784.cellPoint s y))
        (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3))) :
    Set.EqOn
      (MWLitSpModeContract784.modeProjFun m
        (MWLitSpModeContract784.modeProjFun n h))
      (if m = n ∨ m = -n then MWLitSpModeContract784.modeProjFun n h else 0)
      (KWMW268.Q0box 0) := by
  intro p hp
  have hy : p 3 ∈ Set.Ioo (0 : ℝ) 4 := hp.2
  let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)
  let μ : Measure (Fin 3 → ℝ) := volume.restrict B
  let x : Fin 3 → ℝ := fun j => p j.castSucc
  let f : (Fin 3 → ℝ) → KWFmu370.St := fun s => h (MWLitSpModeContract784.cellPoint s (p 3))
  have hf : IntegrableOn f B volume := hint (p 3) hy
  have hF_int : Integrable
      (Function.uncurry (fun t s : Fin 3 → ℝ =>
        (MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
          MWLitSpModeContract784.modeKernel n (fun j => t j - s j)) • f s))
      (μ.prod μ) := product_integrable m n x f hf
  have hinner : ∀ t : Fin 3 → ℝ,
      MWLitSpModeContract784.modeKernel m (fun j => x j - t j) •
        MWLitSpModeContract784.modeProjFun n h (MWLitSpModeContract784.cellPoint t (p 3)) =
      (1 / 216 : ℝ) • ∫ s,
        (MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
          MWLitSpModeContract784.modeKernel n (fun j => t j - s j)) • f s ∂μ := by
    intro t
    unfold MWLitSpModeContract784.modeProjFun
    simp only [cellPoint_castSucc, cellPoint_three]
    rw [smul_comm (MWLitSpModeContract784.modeKernel m (fun j => x j - t j)) (1 / 216 : ℝ)]
    congr 1
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    exact smul_smul _ _ (f s)
  change (1 / 216 : ℝ) • (∫ t,
      MWLitSpModeContract784.modeKernel m (fun j => x j - t j) •
        MWLitSpModeContract784.modeProjFun n h (MWLitSpModeContract784.cellPoint t (p 3)) ∂μ) =
    (if m = n ∨ m = -n then MWLitSpModeContract784.modeProjFun n h else 0) p
  simp_rw [hinner]
  rw [integral_smul, integral_integral_swap hF_int]
  have houter : ∀ s : Fin 3 → ℝ,
      (∫ t, (MWLitSpModeContract784.modeKernel m (fun j => x j - t j) *
        MWLitSpModeContract784.modeKernel n (fun j => t j - s j)) • f s ∂μ) =
      (if m = n ∨ m = -n then
        216 * MWLitSpModeContract784.modeKernel n (fun j => x j - s j)
      else 0) • f s := by
    intro s
    rw [integral_smul_const _ (f s), modeKernel_conv m n x s]
  simp_rw [houter]
  split_ifs with hcond
  · simp_rw [mul_smul (216 : ℝ)]
    rw [integral_smul (216 : ℝ), smul_smul (1 / 216 : ℝ) (216 : ℝ)]
    norm_num
    rfl
  · simp_rw [zero_smul]
    rw [integral_zero, smul_zero, smul_zero]
    rfl

end

end MWLitPairedProjectionOrthogonality910
