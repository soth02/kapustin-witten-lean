import Input2CompactKnotDiagonal198
import Input2AmbientCutoffDiagonal200
import ExhCutoffFamilyOnSharedSeamCarrier
import CommDomain371
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2GlobalKnotMassDiagonal208
theorem global_diagonal_of_knot_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (hmass_plus : Integrable (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX)
    (hmass_minus : Integrable (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 + d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX) :
    ⟪(LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX),
      (u : Carrier muX)⟫_ℂ =
      ⟪(u : Carrier muX),
        (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX)⟫_ℂ := by
  obtain ⟨χ, hχ, hχ01, ⟨C, hC⟩, hχ1, hχ0⟩ := KWCutoff366.cutoff_family
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0 0 0)
  have hχ_abs : ∀ (n : ℕ) (x : X3), |χ n x| ≤ 1 := by
    intro n x
    obtain ⟨h0, h1⟩ := hχ01 n x
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hχb : ∀ n : ℕ, ∃ B : ℝ, ∀ x : X3, |χ n x| ≤ B ∧
      ∀ j : Fin 3, |fderiv ℝ (χ n) x (Pi.single j 1)| ≤ B := by
    intro n
    refine ⟨max 1 C, fun x => ⟨?_, fun j => ?_⟩⟩
    · exact (hχ_abs n x).trans (le_max_left 1 C)
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact (hC n x j).trans ((div_le_self hC0 hden).trans (le_max_right 1 C))
  let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let a : X3 → CValue :=
    ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue)
  let main : ℕ → X3 → ℂ := fun n x =>
    (((χ n x) ^ 2 : ℝ) : ℂ) * (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
  let error : ℕ → X3 → ℂ := fun n x =>
    ∑ j : Fin 3,
      ((χ n x * fderiv ℝ (χ n) x (Pi.single j 1) : ℝ) : ℂ) *
        (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
          ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)
  have hpos : ∀ᵐ x ∂muX, 0 < x 2 := by
    have hm : MeasurableSet {x : X3 | 0 < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
    exact ae_restrict_mem hm
  have hstep : ∀ n : ℕ,
      Integrable (main n) muX ∧ Integrable (error n) muX ∧
        (∫ x, main n x ∂muX) + (∫ x, error n x ∂muX) = 0 := by
    intro n
    obtain ⟨v, hv, hmain_n, herror_n, hdef_n⟩ :=
      Input2AmbientCutoffDiagonal200.ambient_cutoff_diagonal_expansion
        d hs.1 u (χ n) (hχ n) (hχb n)
    let Kn : Set X3 := Metric.closedBall (0 : X3) (2 * ((n : ℝ) + 1)) ∩ {x : X3 | 0 ≤ x 2}
    have hKn_compact : IsCompact Kn :=
      (isCompact_closedBall (0 : X3) (2 * ((n : ℝ) + 1))).inter_right
        (isClosed_le continuous_const (continuous_apply (2 : Fin 3)))
    have hKn_half : Kn ⊆ {x : X3 | 0 ≤ x 2} := fun x hx => hx.2
    have hv_supp : ∀ᵐ x ∂muX, x ∉ Kn → ((v : Carrier muX) : X3 → CValue) x = 0 := by
      filter_upwards [hv, hpos] with x hvx hxpos hxKn
      rw [hvx]
      have hnorm : 2 * ((n : ℝ) + 1) < ‖x‖ := by
        by_contra hle
        push_neg at hle
        apply hxKn
        refine ⟨?_, le_of_lt hxpos⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using hle
      rw [hχ0 n x hnorm, Complex.ofReal_zero, zero_smul]
    have hχ2_meas : AEStronglyMeasurable (fun x : X3 => (χ n x) ^ 2) muX :=
      ((hχ n).continuous.pow 2).aestronglyMeasurable
    have hχ2_bound : ∀ᵐ x ∂muX, ‖(χ n x) ^ 2‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (χ n x))]
      obtain ⟨h0, h1⟩ := hχ01 n x
      nlinarith
    have hv_mass_plus : Integrable (fun x : X3 =>
        ‖((v : Carrier muX) : X3 → CValue) x‖ ^ 2 /
          Real.sqrt ((x 0 - d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX := by
      refine (hmass_plus.bdd_mul' hχ2_meas hχ2_bound).congr ?_
      filter_upwards [hv] with x hvx
      rw [hvx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
    have hv_mass_minus : Integrable (fun x : X3 =>
        ‖((v : Carrier muX) : X3 → CValue) x‖ ^ 2 /
          Real.sqrt ((x 0 + d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX := by
      refine (hmass_minus.bdd_mul' hχ2_meas hχ2_bound).congr ?_
      filter_upwards [hv] with x hvx
      rw [hvx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
    have hv_diag :
        ⟪(LinearPMap.adjoint (KWHx644.T_d d hs.1) v : Carrier muX),
          (v : Carrier muX)⟫_ℂ =
          ⟪(v : Carrier muX),
            (LinearPMap.adjoint (KWHx644.T_d d hs.1) v : Carrier muX)⟫_ℂ :=
      Input2CompactKnotDiagonal198.compact_diagonal_of_knot_mass
        d hs v Kn hKn_compact hKn_half hv_supp hv_mass_plus hv_mass_minus
    refine ⟨hmain_n, herror_n, ?_⟩
    rw [hdef_n, hv_diag, sub_self]
  have hu1 := L2.integrable_inner (𝕜 := ℂ)
    (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) (u : Carrier muX)
  have hu2 := L2.integrable_inner (𝕜 := ℂ)
    (u : Carrier muX) (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX)
  have hq_int : Integrable (fun x : X3 => ⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) muX :=
    hu1.sub hu2
  have hmain_bound : ∀ n : ℕ, ∀ᵐ x ∂muX,
      ‖main n x‖ ≤ ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ := by
    intro n
    refine Filter.Eventually.of_forall (fun x => ?_)
    dsimp only [main]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (χ n x))]
    have hχ_sq : (χ n x) ^ 2 ≤ 1 := by
      obtain ⟨h0, h1⟩ := hχ01 n x
      nlinarith
    calc (χ n x) ^ 2 * ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖
        ≤ 1 * ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right hχ_sq (norm_nonneg _)
      _ = ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ := one_mul _
  have hmain_pt : ∀ᵐ x ∂muX,
      Filter.Tendsto (fun n : ℕ => main n x) Filter.atTop
        (nhds (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hχ2_lim : Filter.Tendsto (fun n : ℕ => (((χ n x) ^ 2 : ℝ) : ℂ))
        Filter.atTop (nhds (1 : ℂ)) := by
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hχ1 x).pow 2)
      simpa only [Function.comp_def, one_pow, Complex.ofReal_one] using h1
    simpa only [main, one_mul] using hχ2_lim.mul_const (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
  have hmain_tendsto : Filter.Tendsto (fun n : ℕ => ∫ x, main n x ∂muX) Filter.atTop
      (nhds (∫ x, (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) ∂muX)) :=
    tendsto_integral_of_dominated_convergence
      (fun x : X3 => ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖)
      (fun n => (hstep n).1.aestronglyMeasurable)
      hq_int.norm hmain_bound hmain_pt
  let S : ℝ := ∑ j : Fin 3, ‖KWCommDomain371.principalCLM j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  let g : X3 → ℝ := fun x => (2 * S * C) * ‖f x‖ ^ 2
  have hf_sq_int : Integrable (fun x : X3 => ‖f x‖ ^ 2) muX :=
    ((Lp.memLp (u : Carrier muX)).norm).integrable_sq
  have hg_int : Integrable g muX :=
    hf_sq_int.const_mul (2 * S * C)
  have hbr_bound : ∀ (j : Fin 3) (z : CValue),
      ‖⟪KWPairPrincipal314.principal j z, z⟫_ℂ -
        ⟪z, KWPairPrincipal314.principal j z⟫_ℂ‖ ≤
        2 * ‖KWCommDomain371.principalCLM j‖ * ‖z‖ ^ 2 := by
    intro j z
    have hp : ‖KWPairPrincipal314.principal j z‖ ≤ ‖KWCommDomain371.principalCLM j‖ * ‖z‖ :=
      (KWCommDomain371.principalCLM j).le_opNorm z
    have h1 : ‖⟪KWPairPrincipal314.principal j z, z⟫_ℂ‖ ≤
        ‖KWCommDomain371.principalCLM j‖ * ‖z‖ ^ 2 := by
      have h := (norm_inner_le_norm (𝕜 := ℂ) (KWPairPrincipal314.principal j z) z).trans
        (mul_le_mul_of_nonneg_right hp (norm_nonneg z))
      linarith [show ‖KWCommDomain371.principalCLM j‖ * ‖z‖ * ‖z‖ =
        ‖KWCommDomain371.principalCLM j‖ * ‖z‖ ^ 2 by ring]
    have h2 : ‖⟪z, KWPairPrincipal314.principal j z⟫_ℂ‖ ≤
        ‖KWCommDomain371.principalCLM j‖ * ‖z‖ ^ 2 := by
      have h := (norm_inner_le_norm (𝕜 := ℂ) z (KWPairPrincipal314.principal j z)).trans
        (mul_le_mul_of_nonneg_left hp (norm_nonneg z))
      linarith [show ‖z‖ * (‖KWCommDomain371.principalCLM j‖ * ‖z‖) =
        ‖KWCommDomain371.principalCLM j‖ * ‖z‖ ^ 2 by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have herror_sharp : ∀ (n : ℕ) (x : X3),
      ‖error n x‖ ≤ (2 * S * C / ((n : ℝ) + 1)) * ‖f x‖ ^ 2 := by
    intro n x
    let M : ℝ := C / ((n : ℝ) + 1)
    have hden_pos : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM0 : 0 ≤ M := div_nonneg hC0 hden_pos.le
    have hterm : ∀ j : Fin 3,
        ‖((χ n x * fderiv ℝ (χ n) x (Pi.single j 1) : ℝ) : ℂ) *
          (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
            ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)‖ ≤
          ‖KWCommDomain371.principalCLM j‖ * (2 * M * ‖f x‖ ^ 2) := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hrs : |χ n x| * |fderiv ℝ (χ n) x (Pi.single j 1)| ≤ M := by
        have h := mul_le_mul (hχ_abs n x) (hC n x j) (abs_nonneg _) zero_le_one
        dsimp only [M]
        linarith
      have hbr := hbr_bound j (f x)
      have hmul := mul_le_mul hrs hbr (norm_nonneg _) hM0
      linarith [show M * (2 * ‖KWCommDomain371.principalCLM j‖ * ‖f x‖ ^ 2) =
        ‖KWCommDomain371.principalCLM j‖ * (2 * M * ‖f x‖ ^ 2) by ring]
    calc ‖error n x‖
        ≤ ∑ j : Fin 3,
            ‖((χ n x * fderiv ℝ (χ n) x (Pi.single j 1) : ℝ) : ℂ) *
              (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
                ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)‖ :=
          norm_sum_le Finset.univ _
      _ ≤ ∑ j : Fin 3, ‖KWCommDomain371.principalCLM j‖ * (2 * M * ‖f x‖ ^ 2) :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = S * (2 * M * ‖f x‖ ^ 2) := by
          dsimp only [S]
          rw [← Finset.sum_mul]
      _ = (2 * S * C / ((n : ℝ) + 1)) * ‖f x‖ ^ 2 := by
          dsimp only [M]
          ring
  have herror_bound : ∀ n : ℕ, ∀ᵐ x ∂muX, ‖error n x‖ ≤ g x := by
    intro n
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2SC0 : 0 ≤ 2 * S * C := by nlinarith
    have hdiv : 2 * S * C / ((n : ℝ) + 1) ≤ 2 * S * C := div_le_self h2SC0 hden
    exact (herror_sharp n x).trans (mul_le_mul_of_nonneg_right hdiv (sq_nonneg ‖f x‖))
  have herror_pt : ∀ᵐ x ∂muX,
      Filter.Tendsto (fun n : ℕ => error n x) Filter.atTop (nhds (0 : ℂ)) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hterm_lim : ∀ j : Fin 3,
        Filter.Tendsto (fun n : ℕ =>
          ((χ n x * fderiv ℝ (χ n) x (Pi.single j 1) : ℝ) : ℂ) *
            (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
              ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ))
          Filter.atTop (nhds (0 : ℂ)) := by
      intro j
      have hd_lim : Filter.Tendsto (fun n : ℕ => fderiv ℝ (χ n) x (Pi.single j 1))
          Filter.atTop (nhds (0 : ℝ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hden_pos : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1 : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have hlt : C / ((n : ℝ) + 1) < ε := (div_lt_iff₀ hden_pos).mpr (by nlinarith)
        exact (hC n x j).trans_lt hlt
      have hχd_lim : Filter.Tendsto (fun n : ℕ => χ n x * fderiv ℝ (χ n) x (Pi.single j 1))
          Filter.atTop (nhds (0 : ℝ)) := by
        simpa only [mul_zero] using (hχ1 x).mul hd_lim
      have hχd_c : Filter.Tendsto
          (fun n : ℕ => ((χ n x * fderiv ℝ (χ n) x (Pi.single j 1) : ℝ) : ℂ))
          Filter.atTop (nhds (0 : ℂ)) := by
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hχd_lim
        simpa only [Function.comp_def, Complex.ofReal_zero] using hc
      simpa only [zero_mul] using hχd_c.mul_const
        (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
          ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)
    have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin 3))
      (fun j _ => hterm_lim j)
    simpa only [error, Finset.sum_const_zero] using hsum
  have herror_tendsto0 : Filter.Tendsto (fun n : ℕ => ∫ x, error n x ∂muX) Filter.atTop
      (nhds (∫ x : X3, (0 : ℂ) ∂muX)) :=
    tendsto_integral_of_dominated_convergence g
      (fun n => (hstep n).2.1.aestronglyMeasurable)
      hg_int herror_bound herror_pt
  have herror_tendsto : Filter.Tendsto (fun n : ℕ => ∫ x, error n x ∂muX) Filter.atTop
      (nhds (0 : ℂ)) := by
    simpa only [integral_zero] using herror_tendsto0
  have hsum_tendsto : Filter.Tendsto
      (fun n : ℕ => (∫ x, main n x ∂muX) + (∫ x, error n x ∂muX)) Filter.atTop
      (nhds (∫ x, (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) ∂muX)) := by
    simpa only [add_zero] using hmain_tendsto.add herror_tendsto
  have hzero_tendsto : Filter.Tendsto
      (fun n : ℕ => (∫ x, main n x ∂muX) + (∫ x, error n x ∂muX)) Filter.atTop
      (nhds (0 : ℂ)) :=
    tendsto_const_nhds.congr (fun n => ((hstep n).2.2).symm)
  have hint_zero : (∫ x, (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) ∂muX) = 0 :=
    tendsto_nhds_unique hsum_tendsto hzero_tendsto
  have hdef :
      ⟪(LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX),
        (u : Carrier muX)⟫_ℂ -
        ⟪(u : Carrier muX),
          (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX)⟫_ℂ = 0 := by
    rw [L2.inner_def, L2.inner_def, ← integral_sub hu1 hu2]
    exact hint_zero
  exact sub_eq_zero.mp hdef
end Input2GlobalKnotMassDiagonal208
