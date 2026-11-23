import Polar634
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# 619 PROOF R2 cutoff and R3 outer-shell limit (job 640)

`chi` is the explicit C1 transition of 619 PROOF R2. `cutoff_c1_and_mass` is R2's
cutoff clause list; `outer_shell_limit` is R3, proved through
`Polar634.polar_integral_radialSet` at `S = Ioo 1 (1 + δ)`, the substitution
`r = 1 + δ t`, and continuity of parametric integrals (dominated convergence).
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace Shell640

/-- 619 PROOF R2: `1` for `t ≤ 0`, `1 - 3t² + 2t³` on `(0,1)`, `0` for `t ≥ 1`. -/
noncomputable def chi (t : ℝ) : ℝ := if t ≤ 0 then 1 else if t < 1 then 1 - 3 * t ^ 2 + 2 * t ^ 3 else 0

/-- clamp to `[0,1]` -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

/-- explicit derivative of `chi` -/
noncomputable def chiD (t : ℝ) : ℝ := -(6 * clamp01 t * (1 - clamp01 t))

lemma clamp01_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  simp [clamp01, min_eq_left h1, max_eq_right h0]

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

lemma continuous_chiD : Continuous chiD := by
  unfold chiD
  exact ((continuous_const.mul continuous_clamp01).mul (continuous_const.sub continuous_clamp01)).neg

lemma chiD_of_nonpos {t : ℝ} (h : t ≤ 0) : chiD t = 0 := by
  simp [chiD, clamp01, min_eq_left (h.trans zero_le_one), max_eq_left h]

lemma chiD_of_one_le {t : ℝ} (h : 1 ≤ t) : chiD t = 0 := by
  simp [chiD, clamp01, min_eq_right h]

lemma chiD_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : chiD t = -(6 * t * (1 - t)) := by
  simp [chiD, clamp01_of_mem h0 h1]

lemma hasDerivAt_poly (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - 3 * s ^ 2 + 2 * s ^ 3) (-(6 * t * (1 - t))) t := by
  have h := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 3)).add
    ((hasDerivAt_pow 3 t).const_mul 2)
  convert h using 1
  push_cast
  ring

lemma chi_eq_poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : chi s = 1 - 3 * s ^ 2 + 2 * s ^ 3 := by
  unfold chi
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rw [if_neg (not_le.2 h0), if_pos h1]
    · subst h1; norm_num
  · subst h0; norm_num

lemma chi_hasDerivAt (t : ℝ) : HasDerivAt chi (chiD t) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [chiD_of_nonpos ht.le]
    refine (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [chi, (show s ≤ 0 from le_of_lt hs)]
  · subst ht
    rw [chiD_of_nonpos le_rfl]
    have h1 : HasDerivWithinAt chi 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) _ (1:ℝ)).congr (fun s hs => by simp [chi, show s ≤ 0 from hs])
        (by simp [chi])
    have h2 : HasDerivWithinAt chi 0 (Icc 0 1) 0 := by
      have := ((hasDerivAt_poly 0).hasDerivWithinAt (s := Icc (0:ℝ) 1)).congr
        (fun s hs => chi_eq_poly hs.1 hs.2) (chi_eq_poly le_rfl zero_le_one)
      simpa using this
    refine (h1.union h2).hasDerivAt (mem_of_superset (Iio_mem_nhds one_pos) ?_)
    intro s hs
    by_cases h : s ≤ 0
    · exact Or.inl h
    · exact Or.inr ⟨le_of_lt (not_le.1 h), le_of_lt hs⟩
  · rcases lt_trichotomy t 1 with ht1 | ht1 | ht1
    · rw [chiD_of_mem ht.le ht1.le]
      refine (hasDerivAt_poly t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht ht1] with s hs
      exact chi_eq_poly hs.1.le hs.2.le
    · subst ht1
      rw [chiD_of_one_le le_rfl]
      have h1 : HasDerivWithinAt chi 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1:ℝ) _ (0:ℝ)).congr
          (fun s hs => by
            have hs' : (1:ℝ) ≤ s := hs
            simp [chi, not_le.2 (lt_of_lt_of_le one_pos hs'), not_lt.2 hs'])
          (by simp [chi])
      have h2 : HasDerivWithinAt chi 0 (Icc 0 1) 1 := by
        have := ((hasDerivAt_poly 1).hasDerivWithinAt (s := Icc (0:ℝ) 1)).congr
          (fun s hs => chi_eq_poly hs.1 hs.2) (chi_eq_poly zero_le_one le_rfl)
        simpa using this
      refine (h2.union h1).hasDerivAt (mem_of_superset (Ioi_mem_nhds one_pos) ?_)
      intro s hs
      by_cases h : s ≤ 1
      · exact Or.inl ⟨le_of_lt hs, h⟩
      · exact Or.inr (le_of_lt (not_le.1 h))
    · rw [chiD_of_one_le ht1.le]
      refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      have hs' : (1:ℝ) < s := hs
      simp [chi, not_le.2 (lt_trans one_pos hs'), not_lt.2 hs'.le]

lemma deriv_chi : deriv chi = chiD := funext fun t => (chi_hasDerivAt t).deriv

/-- R2 clause: `chi` is C¹ on ℝ. -/
theorem chi_contDiff_one : ContDiff ℝ 1 chi :=
  contDiff_one_iff_deriv.2 ⟨fun t => (chi_hasDerivAt t).differentiableAt,
    by rw [deriv_chi]; exact continuous_chiD⟩

/-- R2 clause: range `0 ≤ chi ≤ 1`. -/
theorem chi_range (t : ℝ) : 0 ≤ chi t ∧ chi t ≤ 1 := by
  unfold chi
  split_ifs with h0 h1
  · norm_num
  · have ht : 0 < t := lt_of_not_le h0
    have a : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
    have b : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
    constructor <;> nlinarith [a, b]
  · norm_num

/-- R2 clause: endpoint derivatives vanish. -/
theorem chi_deriv_endpoints : deriv chi 0 = 0 ∧ deriv chi 1 = 0 := by
  rw [deriv_chi]; exact ⟨chiD_of_nonpos le_rfl, chiD_of_one_le le_rfl⟩

/-- R2 clause: `-chi' = 6t(1-t)` on `[0,1]`. -/
theorem neg_deriv_chi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : -deriv chi t = 6 * t * (1 - t) := by
  rw [deriv_chi, chiD_of_mem ht.1 ht.2, neg_neg]

lemma integral_chiD : ∫ t in (0:ℝ)..1, chiD t = -1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => chi_hasDerivAt t)
    (continuous_chiD.intervalIntegrable 0 1)]
  norm_num [chi]

/-- R2 clause: mass `∫₀¹ -chi' = 1`. -/
theorem chi_mass : ∫ t in (0:ℝ)..1, -deriv chi t = 1 := by
  rw [deriv_chi, intervalIntegral.integral_neg, integral_chiD, neg_neg]

/-- **619 PROOF R2 `cutoff_c1_and_mass`.** -/
theorem cutoff_c1_and_mass :
    ContDiff ℝ 1 chi ∧ (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧ deriv chi 0 = 0 ∧ deriv chi 1 = 0 ∧
      (∀ t ∈ Icc (0:ℝ) 1, -deriv chi t = 6 * t * (1 - t)) ∧
      ∫ t in (0:ℝ)..1, -deriv chi t = 1 :=
  ⟨chi_contDiff_one, chi_range, chi_deriv_endpoints.1, chi_deriv_endpoints.2, neg_deriv_chi,
    chi_mass⟩

/-! ## R3 outer shell -/

-- (no local notation: its macro aux constants are compiled; census R-CENSUS-124)

/-- 619 R3 cutoff `ψ_δ(y) = chi((‖y‖-1)/δ)`. -/
noncomputable def psi (δ : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : ℝ := chi ((‖y‖ - 1) / δ)

/-- 619 R3 shell gradient `grad ψ_δ = (chi'((r-1)/δ)/δ) ω`, `ω = y/‖y‖`. -/
noncomputable def gradPsi (δ : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) := (deriv chi ((‖y‖ - 1) / δ) / δ) • (‖y‖⁻¹ • y)

lemma inner_gradPsi (δ : ℝ) (y a : (EuclideanSpace ℝ (Fin 3))) :
    inner (gradPsi δ y) a = chiD ((‖y‖ - 1) / δ) / δ * ‖y‖⁻¹ * inner y a := by
  simp only [gradPsi, deriv_chi, real_inner_smul_left, mul_assoc]

/-- shell integrand after substitution (clamped so it is globally continuous) -/
noncomputable def G (A : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (d : ℝ) (p : ℝ × sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) (t : ℝ) : ℝ :=
  (1 + max (-(d/2)) (min p.1 (d/2)) * clamp01 t) ^ 2 * chiD t *
    inner ((p.2 : (EuclideanSpace ℝ (Fin 3)))) (A ((1 + max (-(d/2)) (min p.1 (d/2)) * clamp01 t) • (p.2 : (EuclideanSpace ℝ (Fin 3)))))

lemma abs_clampd_le {d x : ℝ} (hd : 0 < d) : |max (-(d/2)) (min x (d/2))| ≤ d / 2 := by
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma mem_thick {d a : ℝ} (hd : 0 < d) (ha : |a| < d) (ω : sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) :
    (1 + a) • (ω : (EuclideanSpace ℝ (Fin 3))) ∈ thickening d (sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) := by
  rw [mem_thickening_iff]
  refine ⟨ω, ω.2, ?_⟩
  rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω,
    mul_one, Real.norm_eq_abs]
  exact ha

lemma continuous_G (A : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 3))) (hA : ContinuousOn A U) (d : ℝ) (hd : 0 < d)
    (hdU : thickening d (sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) ⊆ U) : Continuous (Function.uncurry (G A d)) := by
  have hc : Continuous fun q : (ℝ × sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) × ℝ =>
      max (-(d/2)) (min q.1.1 (d/2)) * clamp01 q.2 :=
    (continuous_const.max (continuous_fst.fst.min continuous_const)).mul
      (continuous_clamp01.comp continuous_snd)
  have hpt : Continuous fun q : (ℝ × sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) × ℝ =>
      (1 + max (-(d/2)) (min q.1.1 (d/2)) * clamp01 q.2) • (q.1.2 : (EuclideanSpace ℝ (Fin 3))) :=
    (continuous_const.add hc).smul (continuous_subtype_val.comp continuous_fst.snd)
  have hmem : ∀ q : (ℝ × sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) × ℝ,
      (1 + max (-(d/2)) (min q.1.1 (d/2)) * clamp01 q.2) • (q.1.2 : (EuclideanSpace ℝ (Fin 3))) ∈ U := by
    intro q
    apply hdU
    apply mem_thick hd _ q.1.2
    have h1 := abs_clampd_le (x := q.1.1) hd
    have h2a : 0 ≤ clamp01 q.2 := le_max_left _ _
    have h2b : clamp01 q.2 ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [abs_mul, abs_of_nonneg h2a]
    have h3 := mul_le_mul h1 h2b h2a (by linarith : (0:ℝ) ≤ d / 2)
    linarith
  have hAc : Continuous fun q : (ℝ × sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) × ℝ =>
      A ((1 + max (-(d/2)) (min q.1.1 (d/2)) * clamp01 q.2) • (q.1.2 : (EuclideanSpace ℝ (Fin 3)))) :=
    hA.comp_continuous hpt hmem
  unfold Function.uncurry G
  exact (((continuous_const.add hc).pow 2).mul (continuous_chiD.comp continuous_snd)).mul
    ((continuous_subtype_val.comp continuous_fst.snd).inner hAc)

/-- **619 PROOF R3 `outer_shell_limit`.** -/
theorem outer_shell_limit (A : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (hSU : sphere (0:(EuclideanSpace ℝ (Fin 3))) 1 ⊆ U) (hA : ContinuousOn A U) :
    Tendsto (fun δ : ℝ => ∫ y, (inner (gradPsi δ y) (A y) : ℝ)) (𝓝[>] 0)
      (𝓝 (-∫ ω : sphere (0:(EuclideanSpace ℝ (Fin 3))) 1, (inner (A ω) (ω : (EuclideanSpace ℝ (Fin 3))) : ℝ)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere))) := by
  obtain ⟨d, hd, hdU⟩ := (isCompact_sphere (0:(EuclideanSpace ℝ (Fin 3))) 1).exists_thickening_subset_open hU hSU
  haveI : CompactSpace (sphere (0:(EuclideanSpace ℝ (Fin 3))) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  -- continuity of the substituted functional
  have hF : Continuous fun p : ℝ × sphere (0:(EuclideanSpace ℝ (Fin 3))) 1 => ∫ t in (0:ℝ)..1, G A d p t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_G A U hA d hd hdU) 0 1
  have hΦ : Continuous fun δ : ℝ => ∫ ω in univ, (∫ t in (0:ℝ)..1, G A d (δ, ω) t) ∂σ :=
    continuous_parametric_integral_of_continuous
      (f := fun δ ω => ∫ t in (0:ℝ)..1, G A d (δ, ω) t) (hF.comp continuous_id) isCompact_univ
  -- value at δ = 0
  have h0 : (∫ ω in univ, (∫ t in (0:ℝ)..1, G A d ((0:ℝ), ω) t) ∂σ)
      = -∫ ω : sphere (0:(EuclideanSpace ℝ (Fin 3))) 1, (inner (A ω) (ω : (EuclideanSpace ℝ (Fin 3))) : ℝ) ∂σ := by
    rw [Measure.restrict_univ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hmm : max (-(d/2)) (min (0:ℝ) (d/2)) = 0 := by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    simp only [G, hmm, zero_mul, add_zero, one_pow, one_mul, one_smul]
    rw [intervalIntegral.integral_mul_const, integral_chiD, real_inner_comm]
    ring
  -- equality with the shell integral for small δ > 0
  have heq : ∀ δ ∈ Ioo (0:ℝ) (d/2), ∫ y, (inner (gradPsi δ y) (A y) : ℝ)
      = ∫ ω in univ, (∫ t in (0:ℝ)..1, G A d (δ, ω) t) ∂σ := by
    intro δ hδ
    obtain ⟨hδ0, hδd⟩ := hδ
    set g : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun y => (inner (gradPsi δ y) (A y) : ℝ) with hg
    have hvan : ∀ y, y ∉ (norm ⁻¹' Ioo 1 (1 + δ) : Set (EuclideanSpace ℝ (Fin 3))) → g y = 0 := by
      intro y hy
      simp only [mem_preimage, mem_Ioo, not_and_or, not_lt] at hy
      simp only [hg, inner_gradPsi]
      rcases hy with hy | hy
      · rw [chiD_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)]; ring
      · rw [chiD_of_one_le ((one_le_div hδ0).2 (by linarith))]; ring
    have hK : IsCompact (norm ⁻¹' Icc 1 (1 + δ) : Set (EuclideanSpace ℝ (Fin 3))) :=
      (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin 3))) (1 + δ)).of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm)
        (fun y hy => by simpa [mem_closedBall, dist_zero_right] using hy.2)
    have hKU : (norm ⁻¹' Icc 1 (1 + δ) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U := by
      intro y hy
      have hy1 : (1:ℝ) ≤ ‖y‖ := hy.1
      have hy0 : ‖y‖ ≠ 0 := by linarith
      apply hdU
      rw [mem_thickening_iff]
      refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0]
      · rw [dist_eq_norm]
        have : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hy1), sub_mul, one_mul,
          inv_mul_cancel₀ hy0]
        have := hy.2; linarith
    have hgc : ContinuousOn g (norm ⁻¹' Icc 1 (1 + δ)) := by
      have e : g = fun y => chiD ((‖y‖ - 1) / δ) / δ * ‖y‖⁻¹ * inner y (A y) := by
        funext y; exact inner_gradPsi δ y (A y)
      rw [e]
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact ((continuous_chiD.comp ((continuous_norm.sub continuous_const).div_const δ)).div_const
          δ).continuousOn
      · exact (continuous_norm.continuousOn).inv₀ (fun y hy => by
          have : (1:ℝ) ≤ ‖y‖ := hy.1; linarith)
      · exact continuous_id.continuousOn.inner (hA.mono hKU)
    have hint : IntegrableOn g (norm ⁻¹' Ioo 1 (1 + δ)) :=
      (hgc.integrableOn_compact hK).mono_set (preimage_mono Ioo_subset_Icc_self)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
      Polar634.polar_integral_radialSet g _ measurableSet_Ioo hint, Measure.restrict_univ]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hsub : Ioi (0:ℝ) ∩ Ioo 1 (1 + δ) = Ioo 1 (1 + δ) :=
      inter_eq_right.2 (fun r hr => lt_trans one_pos hr.1)
    simp only
    rw [hsub]
    set h : ℝ → ℝ := fun r => r ^ 2 * (chiD ((r - 1) / δ) / δ) *
      inner (ω : (EuclideanSpace ℝ (Fin 3))) (A (r • (ω : (EuclideanSpace ℝ (Fin 3))))) with hh
    have step1 : ∫ r in Ioo 1 (1 + δ), r ^ 2 * g (r • (ω : (EuclideanSpace ℝ (Fin 3)))) = ∫ r in Ioo 1 (1 + δ), h r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < r := lt_trans one_pos hr.1
      have hn : ‖r • (ω : (EuclideanSpace ℝ (Fin 3)))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      simp only [hg, hh, inner_gradPsi, hn, real_inner_smul_left]
      field_simp
      ring
    rw [step1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have step2 : ∫ r in (1:ℝ)..1 + δ, h r = δ • ∫ t in (0:ℝ)..1, h (1 + δ * t) := by
      rw [intervalIntegral.integral_comp_add_mul h hδ0.ne' 1, smul_smul, mul_inv_cancel₀ hδ0.ne',
        one_smul, mul_zero, add_zero, mul_one]
    rw [step2, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hcl : max (-(d/2)) (min δ (d/2)) = δ := by
      rw [min_eq_left hδd.le, max_eq_right (by linarith)]
    have ht' : (1 + δ * t - 1) / δ = t := by field_simp
    simp only [hh, G, hcl, clamp01_of_mem ht.1 ht.2, ht']
    field_simp
  have hlim := (hΦ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [h0] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < d / 2 by linarith)] with δ hδ
  exact (heq δ hδ).symm

/-! ## `gradPsi` is the gradient of `psi δ` (every point, `δ > 0`) -/

lemma hasFDerivAt_norm' {y : (EuclideanSpace ℝ (Fin 3))} (hy : y ≠ 0) :
    HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin 3)) => ‖x‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h := (Real.hasDerivAt_sqrt (pow_pos hy' 2).ne').comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have e : (fun x : (EuclideanSpace ℝ (Fin 3)) => ‖x‖) = Real.sqrt ∘ (fun x : (EuclideanSpace ℝ (Fin 3)) => ‖x‖ ^ 2) :=
    funext fun x => (Real.sqrt_sq (norm_nonneg x)).symm
  rw [e]
  convert h using 1
  rw [Real.sqrt_sq hy'.le]
  ext v
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem psi_hasFDerivAt (δ : ℝ) (hδ : 0 < δ) (y : (EuclideanSpace ℝ (Fin 3))) :
    HasFDerivAt (psi δ) (innerSL ℝ (gradPsi δ y)) y := by
  by_cases hy : ‖y‖ < 1
  · have hg : gradPsi δ y = 0 := by
      have hn : (‖y‖ - 1) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith : ‖y‖ - 1 ≤ 0) hδ.le
      simp only [gradPsi, deriv_chi, chiD_of_nonpos hn, zero_div, zero_smul]
    rw [hg, map_zero]
    refine (hasFDerivAt_const (1:ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with x hx
    have hx' : ‖x‖ < 1 := hx
    simp only [psi, chi]
    rw [if_pos (div_nonpos_of_nonpos_of_nonneg (by linarith : ‖x‖ - 1 ≤ 0) hδ.le)]
  · have hy0 : y ≠ 0 := by
      intro h; rw [h, norm_zero] at hy; exact hy zero_lt_one
    have hin : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin 3)) => (‖x‖ - 1) / δ) (δ⁻¹ • ‖y‖⁻¹ • innerSL ℝ y) y := by
      have := ((hasFDerivAt_norm' hy0).sub_const 1).const_smul δ⁻¹
      convert this using 1
      funext x; rw [smul_eq_mul, div_eq_inv_mul]
    have hc := (chi_hasDerivAt ((‖y‖ - 1) / δ)).comp_hasFDerivAt y hin
    show HasFDerivAt (chi ∘ fun x : (EuclideanSpace ℝ (Fin 3)) => (‖x‖ - 1) / δ) _ y
    convert hc using 1
    ext v
    simp only [gradPsi, deriv_chi, innerSL_apply, ContinuousLinearMap.smul_apply,
      real_inner_smul_left, smul_eq_mul]
    ring

theorem fderiv_psi_apply (δ : ℝ) (hδ : 0 < δ) (y v : (EuclideanSpace ℝ (Fin 3))) :
    fderiv ℝ (psi δ) y v = (inner (gradPsi δ y) v : ℝ) := by
  rw [(psi_hasFDerivAt δ hδ y).fderiv, innerSL_apply]

/-- **619 PROOF R3 `outer_shell_limit`, literal-gradient form**: `∫ ∇ψ_δ · A → -∫_S A(ω)·ω`. -/
theorem outer_shell_limit_fderiv (A : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (hSU : sphere (0:(EuclideanSpace ℝ (Fin 3))) 1 ⊆ U) (hA : ContinuousOn A U) :
    Tendsto (fun δ : ℝ => ∫ y, fderiv ℝ (psi δ) y (A y)) (𝓝[>] 0)
      (𝓝 (-∫ ω : sphere (0:(EuclideanSpace ℝ (Fin 3))) 1, (inner (A ω) (ω : (EuclideanSpace ℝ (Fin 3))) : ℝ)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere))) := by
  refine Tendsto.congr' ?_ (outer_shell_limit A U hU hSU hA)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : (0:ℝ) < δ := hδ
  simp only [fderiv_psi_apply δ hδ']

end Shell640
