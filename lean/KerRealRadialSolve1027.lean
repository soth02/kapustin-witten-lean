import KerRealRadialLaplacian1025
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff

namespace KerRealRadialSolve1027

/-- The fixed-interval weighted average `∫₀¹ v^m k(s v²) dv`. With `u = v²`,
`wavg 2 h s = (1/2) ∫₀¹ √u h(s u) du`. -/
noncomputable def wavg (m : ℕ) (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ m * k (s * v ^ 2)

/-- The radial derivative `A = P'`, i.e. `(1/4) ∫₀¹ √u h(s u) du`. -/
noncomputable def radialA (h : ℝ → ℝ) (s : ℝ) : ℝ := wavg 2 h s / 2

/-- The radial potential `P(s) = ∫_R^s A = -∫_s^R A`. -/
noncomputable def radialP (h : ℝ → ℝ) (R : ℝ) (s : ℝ) : ℝ := ∫ x in R..s, radialA h x

theorem one_le_infty : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-- Differentiation under the fixed `v`-integral, with local uniform domination. -/
theorem hasDerivAt_wavg (m : ℕ) (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k) (s₀ : ℝ) :
    HasDerivAt (wavg m k) (wavg (m + 2) (deriv k) s₀) s₀ := by
  have hkd : Differentiable ℝ k := hk.differentiable le_rfl
  have hkc : Continuous k := hk.continuous
  have hk'c : Continuous (deriv k) := hk.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(|s₀| + 1)) (b := |s₀| + 1)).exists_bound_of_continuousOn
    hk'c.continuousOn
  have h_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (fun v : ℝ => v ^ m * k (s * v ^ 2))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun s =>
      (by fun_prop : Continuous fun v : ℝ => v ^ m * k (s * v ^ 2)).aestronglyMeasurable
  have h_int : Integrable (fun v : ℝ => v ^ m * k (s₀ * v ^ 2))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun v : ℝ => v ^ m * k (s₀ * v ^ 2)).integrableOn_Icc
      (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  have h'_meas : AEStronglyMeasurable (fun v : ℝ => v ^ (m + 2) * deriv k (s₀ * v ^ 2))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous fun v : ℝ => v ^ (m + 2) * deriv k (s₀ * v ^ 2)).aestronglyMeasurable
  have h_bint : Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuous_const : Continuous fun _ : ℝ => C).integrableOn_Icc
      (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  have h_bound : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ x ∈ Metric.ball s₀ 1,
      ‖v ^ (m + 2) * deriv k (x * v ^ 2)‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv x hx => ?_
    obtain ⟨hv0, hv1⟩ := hv
    have hx' : |x| ≤ |s₀| + 1 := by
      have h1 := Metric.mem_ball.mp hx
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub x s₀
      linarith
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have hv2' : 0 ≤ v ^ 2 := by positivity
    have hxv : |x * v ^ 2| ≤ |s₀| + 1 := by
      rw [abs_mul, abs_of_nonneg hv2']
      calc |x| * v ^ 2 ≤ |x| * 1 := mul_le_mul_of_nonneg_left hv2 (abs_nonneg x)
        _ ≤ |s₀| + 1 := by rw [mul_one]; exact hx'
    have hmem : x * v ^ 2 ∈ Set.Icc (-(|s₀| + 1)) (|s₀| + 1) := Set.mem_Icc.mpr (abs_le.mp hxv)
    have hpow : |v| ^ (m + 2) ≤ 1 :=
      pow_le_one₀ (abs_nonneg v) (by rw [abs_of_pos hv0]; exact hv1)
    calc ‖v ^ (m + 2) * deriv k (x * v ^ 2)‖ = |v| ^ (m + 2) * ‖deriv k (x * v ^ 2)‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_pow]
      _ ≤ 1 * C := mul_le_mul hpow (hC _ hmem) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have h_diff : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ x ∈ Metric.ball s₀ 1,
      HasDerivAt (fun x : ℝ => v ^ m * k (x * v ^ 2)) (v ^ (m + 2) * deriv k (x * v ^ 2)) x := by
    refine Filter.Eventually.of_forall fun v x _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => x * v ^ 2) (v ^ 2) x := hasDerivAt_mul_const (v ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => k (x * v ^ 2)) (deriv k (x * v ^ 2) * v ^ 2) x :=
      (hkd (x * v ^ 2)).hasDerivAt.comp x h1
    have h3 := h2.const_mul (v ^ m)
    convert h3 using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := fun s v => v ^ m * k (s * v ^ 2))
    (F' := fun s v => v ^ (m + 2) * deriv k (s * v ^ 2)) (x₀ := s₀) (bound := fun _ => C)
    zero_lt_one h_meas h_int h'_meas h_bound h_bint h_diff
  have e : ∀ (j : ℕ) (g : ℝ → ℝ) (s : ℝ),
      wavg j g s = ∫ v in Set.Ioc (0 : ℝ) 1, v ^ j * g (s * v ^ 2) :=
    fun j g s => intervalIntegral.integral_of_le zero_le_one
  have e2 : wavg m k = fun s => ∫ v in Set.Ioc (0 : ℝ) 1, v ^ m * k (s * v ^ 2) := funext (e m k)
  rw [e2, e (m + 2) (deriv k) s₀]
  exact key.2

/-- Every finite order of smoothness, uniformly over the weight exponent and the profile. -/
theorem contDiff_wavg_nat (n : ℕ) : ∀ (m : ℕ) (k : ℝ → ℝ), ContDiff ℝ (∞ : WithTop ℕ∞) k →
    ContDiff ℝ n (wavg m k) := by
  induction n with
  | zero =>
    intro m k hk
    have hk1 : ContDiff ℝ 1 k := hk.of_le one_le_infty
    exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_wavg m k hk1 s).continuousAt)
  | succ n ih =>
    intro m k hk
    have hk1 : ContDiff ℝ 1 k := hk.of_le one_le_infty
    have hderiv : deriv (wavg m k) = wavg (m + 2) (deriv k) :=
      funext fun s => (hasDerivAt_wavg m k hk1 s).deriv
    have hk' : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv k) := (contDiff_infty_iff_deriv.mp hk).2
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_wavg m k hk1 s).differentiableAt, ?_, ?_⟩
    · intro hn
      exact absurd hn (WithTop.natCast_ne_top n)
    · rw [hderiv]
      exact ih (m + 2) (deriv k) hk'

theorem contDiff_wavg (m : ℕ) (k : ℝ → ℝ) (hk : ContDiff ℝ (∞ : WithTop ℕ∞) k) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (wavg m k) :=
  contDiff_infty.mpr fun n => contDiff_wavg_nat n m k hk

/-- The ODE for the averages, at every real `s` (no case split at `s = 0`):
`v`-integration of `d/dv [v³ h(s v²)] = 3 v² h(s v²) + 2 s v⁴ h'(s v²)` over `[0,1]`. -/
theorem ode_wavg (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (s : ℝ) :
    2 * s * wavg 4 (deriv h) s + 3 * wavg 2 h s = h s := by
  have hhd : Differentiable ℝ h := hh.differentiable le_rfl
  have hhc : Continuous h := hh.continuous
  have hh'c : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hφ : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => v ^ 3 * h (s * v ^ 2))
      (3 * (v ^ 2 * h (s * v ^ 2)) + 2 * s * (v ^ 4 * deriv h (s * v ^ 2))) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => s * v ^ 2) (s * (2 * v)) v := by
      have := (hasDerivAt_pow 2 v).const_mul s
      convert this using 1
      push_cast
      ring
    have h2 : HasDerivAt (fun v : ℝ => h (s * v ^ 2)) (deriv h (s * v ^ 2) * (s * (2 * v))) v :=
      (hhd (s * v ^ 2)).hasDerivAt.comp v h1
    have h3 := (hasDerivAt_pow 3 v).mul h2
    convert h3 using 1
    push_cast
    ring
  have hc1 : Continuous fun v : ℝ => v ^ 2 * h (s * v ^ 2) := by fun_prop
  have hc2 : Continuous fun v : ℝ => v ^ 4 * deriv h (s * v ^ 2) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
    (((hc1.intervalIntegrable 0 1).const_mul 3).add
      ((hc2.intervalIntegrable 0 1).const_mul (2 * s)))
  rw [intervalIntegral.integral_add ((hc1.intervalIntegrable 0 1).const_mul 3)
      ((hc2.intervalIntegrable 0 1).const_mul (2 * s)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hend : (1 : ℝ) ^ 3 * h (s * 1 ^ 2) - 0 ^ 3 * h (s * 0 ^ 2) = h s := by norm_num
  rw [hend] at hint
  unfold wavg
  linear_combination hint

/-- The substitution `t = s v²` on `[0,1]`, proved through the FTC; only here does `√s`
appear, and only for `s ≥ 0`. -/
theorem sqrt_mass_eq (h : ℝ → ℝ) (hhc : Continuous h) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, Real.sqrt t * h t) = 2 * s * Real.sqrt s * wavg 2 h s := by
  have hgc : Continuous fun t : ℝ => Real.sqrt t * h t := by fun_prop
  have hGd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.sqrt t * h t)
      (Real.sqrt x * h x) x := fun x => (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hcomp : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => ∫ t in (0 : ℝ)..(s * v ^ 2), Real.sqrt t * h t)
        (Real.sqrt (s * v ^ 2) * h (s * v ^ 2) * (s * (2 * v))) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => s * v ^ 2) (s * (2 * v)) v := by
      have := (hasDerivAt_pow 2 v).const_mul s
      convert this using 1
      push_cast
      ring
    exact (hGd (s * v ^ 2)).comp v h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
    ((by fun_prop : Continuous fun v : ℝ =>
      Real.sqrt (s * v ^ 2) * h (s * v ^ 2) * (s * (2 * v))).intervalIntegrable 0 1)
  have e1 : s * (1 : ℝ) ^ 2 = s := by ring
  have e0 : s * (0 : ℝ) ^ 2 = 0 := by ring
  rw [e1, e0, intervalIntegral.integral_same, sub_zero] at hftc
  rw [← hftc, wavg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  dsimp only
  rw [Real.sqrt_mul hs, Real.sqrt_sq hv.1]
  ring

/-- Right support of the integrand: the weighted mass up to `s ≥ R` is the mass up to `R`. -/
theorem mass_tail (h : ℝ → ℝ) (hhc : Continuous h) (R : ℝ) (hsupp : ∀ t, R ≤ t → h t = 0)
    (s : ℝ) (hRs : R ≤ s) :
    (∫ t in (0 : ℝ)..s, Real.sqrt t * h t) = ∫ t in (0 : ℝ)..R, Real.sqrt t * h t := by
  have hc : Continuous fun t : ℝ => Real.sqrt t * h t := by fun_prop
  have hzero : (∫ t in R..s, Real.sqrt t * h t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hRs] at ht
      simp [hsupp t ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 R)
    (hc.intervalIntegrable R s), hzero, add_zero]

theorem contDiff_radialA (h : ℝ → ℝ) (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (radialA h) :=
  (contDiff_wavg 2 h hh).div_const 2

theorem hasDerivAt_radialA (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (s : ℝ) :
    HasDerivAt (radialA h) (wavg 4 (deriv h) s / 2) s :=
  (hasDerivAt_wavg 2 h hh s).div_const 2

/-- `4 s A'(s) + 6 A(s) = h(s)` for every real `s`. -/
theorem ode_radialA (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (s : ℝ) :
    4 * s * deriv (radialA h) s + 6 * radialA h s = h s := by
  rw [(hasDerivAt_radialA h hh s).deriv, radialA]
  linear_combination ode_wavg h hh s

/-- `A` vanishes on `[R, ∞)`: this is where `hsupp` and `hmass` are consumed. -/
theorem radialA_eq_zero (h : ℝ → ℝ) (hhc : Continuous h) (R : ℝ) (hR : 0 < R)
    (hsupp : ∀ t, R ≤ t → h t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * h t) = 0) (s : ℝ) (hs : R ≤ s) :
    radialA h s = 0 := by
  have hspos : 0 < s := hR.trans_le hs
  have e := sqrt_mass_eq h hhc s hspos.le
  rw [mass_tail h hhc R hsupp s hs, hmass] at e
  have hne : 2 * s * Real.sqrt s ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hspos.ne') (Real.sqrt_pos.mpr hspos).ne'
  have hw : wavg 2 h s = 0 := by
    rcases mul_eq_zero.mp e.symm with h1 | h1
    · exact absurd h1 hne
    · exact h1
  rw [radialA, hw, zero_div]

theorem deriv_radialP (h : ℝ → ℝ) (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (R : ℝ) :
    deriv (radialP h R) = radialA h :=
  funext fun s => Continuous.deriv_integral (radialA h) (contDiff_radialA h hh).continuous R s

theorem radial_solve (h : ℝ → ℝ)
    (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (R : ℝ) (hR : 0 < R)
    (hsupp : ∀ t, R ≤ t → h t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * h t) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) P ∧
      (∀ s, R ≤ s → P s = 0) ∧
      ∀ s, 0 ≤ s → 4 * s * deriv (deriv P) s + 6 * deriv P s = h s := by
  have hAc : Continuous (radialA h) := (contDiff_radialA h hh).continuous
  refine ⟨radialP h R, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv, deriv_radialP h hh R]
    exact ⟨fun s => (hAc.integral_hasStrictDerivAt R s).hasDerivAt.differentiableAt,
      contDiff_radialA h hh⟩
  · intro s hs
    rw [radialP, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le hs] at hx
      exact radialA_eq_zero h hh.continuous R hR hsupp hmass x hx.1
  · intro s _hs
    rw [deriv_radialP h hh R]
    exact ode_radialA h (hh.of_le one_le_infty) s

end KerRealRadialSolve1027
