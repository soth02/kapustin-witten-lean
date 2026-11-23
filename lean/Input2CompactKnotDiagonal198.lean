import Input2RootpointLocalMass855
import Input2KnotExcision198
import Input2AmbientCutoffDiagonal200
import CommDomain371
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2CompactKnotDiagonal198
theorem compact_diagonal_of_knot_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hhalf : K ⊆ {x : X3 | 0 ≤ x 2})
    (hu : ∀ᵐ x ∂muX, x ∉ K →
      ((u : Carrier muX) : X3 → CValue) x = 0)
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
  obtain ⟨kplus, Bplus, hBplus0, hkplus_n, hkplus_lim, hkplus_inv⟩ :=
    Input2KnotExcision198.knot_excision_family d.a
  obtain ⟨kminus, Bminus, hBminus0, hkminus_n, hkminus_lim, hkminus_inv⟩ :=
    Input2KnotExcision198.knot_excision_family (-d.a)
  let m : ℕ → X3 → ℝ := fun n x => kplus n x * kminus n x
  let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let a : X3 → CValue :=
    ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue)
  let main : ℕ → X3 → ℂ := fun n x =>
    (((m n x) ^ 2 : ℝ) : ℂ) * (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
  let error : ℕ → X3 → ℂ := fun n x =>
    ∑ j : Fin 3,
      ((m n x * fderiv ℝ (m n) x (Pi.single j 1) : ℝ) : ℂ) *
        (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
          ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)
  have hm_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (m n) :=
    fun n => (hkplus_n n).1.mul (hkminus_n n).1
  have hm_bounds : ∀ (n : ℕ) (x : X3), 0 ≤ m n x ∧ m n x ≤ 1 := by
    intro n x
    dsimp only [m]
    have hp := (hkplus_n n).2.1 x
    have hm := (hkminus_n n).2.1 x
    exact ⟨mul_nonneg hp.1 hm.1, by nlinarith⟩
  have hm_abs : ∀ (n : ℕ) (x : X3), |m n x| ≤ 1 := by
    intro n x
    obtain ⟨h0, h1⟩ := hm_bounds n x
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hm_fderiv_eq : ∀ (n : ℕ) (x : X3) (j : Fin 3),
      fderiv ℝ (m n) x (Pi.single j 1) =
        kplus n x * fderiv ℝ (kminus n) x (Pi.single j 1) +
          kminus n x * fderiv ℝ (kplus n) x (Pi.single j 1) := by
    intro n x j
    have hd1 : DifferentiableAt ℝ (kplus n) x := ((hkplus_n n).1.differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (kminus n) x := ((hkminus_n n).1.differentiable (by simp)) x
    have h := congrArg (fun L : X3 →L[ℝ] ℝ => L (Pi.single j 1)) (fderiv_mul hd1 hd2)
    simpa only [m, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] using h
  have hm_fderiv_le : ∀ (n : ℕ) (x : X3) (j : Fin 3),
      |fderiv ℝ (m n) x (Pi.single j 1)| ≤
        |fderiv ℝ (kplus n) x (Pi.single j 1)| +
          |fderiv ℝ (kminus n) x (Pi.single j 1)| := by
    intro n x j
    rw [hm_fderiv_eq n x j]
    have hp := (hkplus_n n).2.1 x
    have hm := (hkminus_n n).2.1 x
    have h1 : |kplus n x * fderiv ℝ (kminus n) x (Pi.single j 1)| ≤
        |fderiv ℝ (kminus n) x (Pi.single j 1)| := by
      rw [abs_mul, abs_of_nonneg hp.1]
      nlinarith [abs_nonneg (fderiv ℝ (kminus n) x (Pi.single j 1)), hp.2]
    have h2 : |kminus n x * fderiv ℝ (kplus n) x (Pi.single j 1)| ≤
        |fderiv ℝ (kplus n) x (Pi.single j 1)| := by
      rw [abs_mul, abs_of_nonneg hm.1]
      nlinarith [abs_nonneg (fderiv ℝ (kplus n) x (Pi.single j 1)), hm.2]
    exact (abs_add_le _ _).trans (by linarith)
  have hm_bounded : ∀ n : ℕ, ∃ C : ℝ, ∀ x : X3, |m n x| ≤ C ∧
      ∀ j : Fin 3, |fderiv ℝ (m n) x (Pi.single j 1)| ≤ C := by
    intro n
    obtain ⟨C1, hC1⟩ := (hkplus_n n).2.2.1
    obtain ⟨C2, hC2⟩ := (hkminus_n n).2.2.1
    refine ⟨1 + |C1| + |C2|, fun x => ⟨?_, fun j => ?_⟩⟩
    · exact (hm_abs n x).trans (by linarith [abs_nonneg C1, abs_nonneg C2])
    · have hle := hm_fderiv_le n x j
      have hd1 : |fderiv ℝ (kplus n) x (Pi.single j 1)| ≤ |C1| :=
        ((hC1 x).2 j).trans (le_abs_self C1)
      have hd2 : |fderiv ℝ (kminus n) x (Pi.single j 1)| ≤ |C2| :=
        ((hC2 x).2 j).trans (le_abs_self C2)
      linarith
  have hstep : ∀ n : ℕ,
      Integrable (main n) muX ∧ Integrable (error n) muX ∧
        (∫ x, main n x ∂muX) + (∫ x, error n x ∂muX) = 0 := by
    intro n
    obtain ⟨v, hv, hmain_n, herror_n, hdef_n⟩ :=
      Input2AmbientCutoffDiagonal200.ambient_cutoff_diagonal_expansion
        d hs.1 u (m n) (hm_smooth n) (hm_bounded n)
    let Kn : Set X3 := K ∩ tsupport (m n)
    have hKn_compact : IsCompact Kn := hK.inter_right (isClosed_tsupport (m n))
    have hKn_half : Kn ⊆ {x : X3 | 0 ≤ x 2} := fun x hx => hhalf hx.1
    have hKn_roots : Disjoint Kn ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set X3) := by
      refine Set.disjoint_left.mpr (fun x hxKn hxR => ?_)
      have hsub1 : tsupport (m n) ⊆ tsupport (kplus n) :=
        closure_mono (fun y hy => fun h0 => hy (by simp [m, h0]))
      have hsub2 : tsupport (m n) ⊆ tsupport (kminus n) :=
        closure_mono (fun y hy => fun h0 => hy (by simp [m, h0]))
      rcases Set.mem_insert_iff.mp hxR with rfl | hneg
      · exact (hkplus_n n).2.2.2 (hsub1 hxKn.2)
      · rw [Set.mem_singleton_iff] at hneg
        subst hneg
        exact (hkminus_n n).2.2.2 (hsub2 hxKn.2)
    have hv_supp : ∀ᵐ x ∂muX, x ∉ Kn → ((v : Carrier muX) : X3 → CValue) x = 0 := by
      filter_upwards [hv, hu] with x hvx hux hxKn
      rw [hvx]
      by_cases hxK : x ∈ K
      · have hxm : x ∉ tsupport (m n) := fun h => hxKn ⟨hxK, h⟩
        rw [image_eq_zero_of_nmem_tsupport hxm, Complex.ofReal_zero, zero_smul]
      · rw [hux hxK, smul_zero]
    have hv_diag :
        ⟪(LinearPMap.adjoint (KWHx644.T_d d hs.1) v : Carrier muX),
          (v : Carrier muX)⟫_ℂ =
          ⟪(v : Carrier muX),
            (LinearPMap.adjoint (KWHx644.T_d d hs.1) v : Carrier muX)⟫_ℂ :=
      (Input2RootpointLocalMass855.rootpoint_supported_error_tendsto_and_diagonal
        d hs v Kn hKn_compact hKn_half hKn_roots hv_supp).2.2
    refine ⟨hmain_n, herror_n, ?_⟩
    rw [hdef_n, hv_diag, sub_self]
  have hpos : ∀ᵐ x ∂muX, 0 < x 2 := by
    have hm : MeasurableSet {x : X3 | 0 < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
    exact ae_restrict_mem hm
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
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m n x))]
    have hm1 : (m n x) ^ 2 ≤ 1 := by
      obtain ⟨h0, h1⟩ := hm_bounds n x
      nlinarith
    calc (m n x) ^ 2 * ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖
        ≤ 1 * ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
      _ = ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ := one_mul _
  have hmain_pt : ∀ᵐ x ∂muX,
      Filter.Tendsto (fun n : ℕ => main n x) Filter.atTop
        (nhds (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)) := by
    filter_upwards [hpos] with x hx
    have hm_lim : Filter.Tendsto (fun n : ℕ => m n x) Filter.atTop (nhds (1 : ℝ)) := by
      simpa only [m, mul_one] using (hkplus_lim x hx).1.mul (hkminus_lim x hx).1
    have hm2_lim : Filter.Tendsto (fun n : ℕ => (((m n x) ^ 2 : ℝ) : ℂ))
        Filter.atTop (nhds (1 : ℂ)) := by
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hm_lim.pow 2)
      simpa only [Function.comp_def, one_pow, Complex.ofReal_one] using h1
    simpa only [main, one_mul] using hm2_lim.mul_const (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
  have hmain_tendsto : Filter.Tendsto (fun n : ℕ => ∫ x, main n x ∂muX) Filter.atTop
      (nhds (∫ x, (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) ∂muX)) :=
    tendsto_integral_of_dominated_convergence
      (fun x : X3 => ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖)
      (fun n => (hstep n).1.aestronglyMeasurable)
      hq_int.norm hmain_bound hmain_pt
  let Rplus : X3 → ℝ := fun x => Real.sqrt ((x 0 - d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)
  let Rminus : X3 → ℝ := fun x => Real.sqrt ((x 0 + d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)
  let S : ℝ := ∑ j : Fin 3, ‖KWCommDomain371.principalCLM j‖
  let g : X3 → ℝ := fun x =>
    (2 * S) * (Bplus * (‖f x‖ ^ 2 / Rplus x) + Bminus * (‖f x‖ ^ 2 / Rminus x))
  have hg_int : Integrable g muX :=
    ((hmass_plus.const_mul Bplus).add (hmass_minus.const_mul Bminus)).const_mul (2 * S)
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
  have herror_bound : ∀ n : ℕ, ∀ᵐ x ∂muX, ‖error n x‖ ≤ g x := by
    intro n
    filter_upwards [hpos] with x hx
    let M : ℝ := Bplus / Rplus x + Bminus / Rminus x
    have hM0 : 0 ≤ M :=
      add_nonneg (div_nonneg hBplus0 (Real.sqrt_nonneg _))
        (div_nonneg hBminus0 (Real.sqrt_nonneg _))
    have hdm : ∀ j : Fin 3, |fderiv ℝ (m n) x (Pi.single j 1)| ≤ M := by
      intro j
      have hle := hm_fderiv_le n x j
      have h1 : |fderiv ℝ (kplus n) x (Pi.single j 1)| ≤ Bplus / Rplus x :=
        hkplus_inv n x hx j
      have h2 : |fderiv ℝ (kminus n) x (Pi.single j 1)| ≤ Bminus / Rminus x := by
        have h2' := hkminus_inv n x hx j
        simpa only [Rminus, sub_neg_eq_add] using h2'
      dsimp only [M]
      linarith
    have hterm : ∀ j : Fin 3,
        ‖((m n x * fderiv ℝ (m n) x (Pi.single j 1) : ℝ) : ℂ) *
          (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
            ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)‖ ≤
          ‖KWCommDomain371.principalCLM j‖ * (2 * M * ‖f x‖ ^ 2) := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hrs : |m n x| * |fderiv ℝ (m n) x (Pi.single j 1)| ≤ M := by
        have h := mul_le_mul (hm_abs n x) (hdm j) (abs_nonneg _) zero_le_one
        linarith
      have hbr := hbr_bound j (f x)
      have hmul := mul_le_mul hrs hbr (norm_nonneg _) hM0
      linarith [show M * (2 * ‖KWCommDomain371.principalCLM j‖ * ‖f x‖ ^ 2) =
        ‖KWCommDomain371.principalCLM j‖ * (2 * M * ‖f x‖ ^ 2) by ring]
    calc ‖error n x‖
        ≤ ∑ j : Fin 3,
            ‖((m n x * fderiv ℝ (m n) x (Pi.single j 1) : ℝ) : ℂ) *
              (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
                ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)‖ :=
          norm_sum_le Finset.univ _
      _ ≤ ∑ j : Fin 3, ‖KWCommDomain371.principalCLM j‖ * (2 * M * ‖f x‖ ^ 2) :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = S * (2 * M * ‖f x‖ ^ 2) := by
          dsimp only [S]
          rw [← Finset.sum_mul]
      _ = g x := by
          dsimp only [g, M]
          ring
  have herror_pt : ∀ᵐ x ∂muX,
      Filter.Tendsto (fun n : ℕ => error n x) Filter.atTop (nhds (0 : ℂ)) := by
    filter_upwards [hpos] with x hx
    have hm_lim : Filter.Tendsto (fun n : ℕ => m n x) Filter.atTop (nhds (1 : ℝ)) := by
      simpa only [m, mul_one] using (hkplus_lim x hx).1.mul (hkminus_lim x hx).1
    have hterm_lim : ∀ j : Fin 3,
        Filter.Tendsto (fun n : ℕ =>
          ((m n x * fderiv ℝ (m n) x (Pi.single j 1) : ℝ) : ℂ) *
            (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
              ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ))
          Filter.atTop (nhds (0 : ℂ)) := by
      intro j
      have hd_lim : Filter.Tendsto (fun n : ℕ => fderiv ℝ (m n) x (Pi.single j 1))
          Filter.atTop (nhds (0 : ℝ)) := by
        have h1 := (hkplus_lim x hx).1.mul ((hkminus_lim x hx).2 j)
        have h2 := (hkminus_lim x hx).1.mul ((hkplus_lim x hx).2 j)
        have hsum : Filter.Tendsto (fun n : ℕ =>
            kplus n x * fderiv ℝ (kminus n) x (Pi.single j 1) +
              kminus n x * fderiv ℝ (kplus n) x (Pi.single j 1))
            Filter.atTop (nhds (0 : ℝ)) := by
          simpa only [mul_zero, add_zero] using h1.add h2
        exact hsum.congr (fun n => (hm_fderiv_eq n x j).symm)
      have hmd_lim : Filter.Tendsto (fun n : ℕ => m n x * fderiv ℝ (m n) x (Pi.single j 1))
          Filter.atTop (nhds (0 : ℝ)) := by
        simpa only [mul_zero] using hm_lim.mul hd_lim
      have hmd_c : Filter.Tendsto
          (fun n : ℕ => ((m n x * fderiv ℝ (m n) x (Pi.single j 1) : ℝ) : ℂ))
          Filter.atTop (nhds (0 : ℂ)) := by
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hmd_lim
        simpa only [Function.comp_def, Complex.ofReal_zero] using hc
      simpa only [zero_mul] using hmd_c.mul_const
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
end Input2CompactKnotDiagonal198
