import Input2HeightCutoffProfile165
set_option autoImplicit false
open Set Filter KWSeamm280
open scoped ContDiff Topology
namespace Input2KnotExcision198

/-! Helpers for the ambient smooth knot-excision family.
The profile is `b0 t = Real.smoothTransition (t - 1)` from accepted 809 (`Input2HeightCutoffProfile165`),
composed with the polynomial squared Euclidean radius `Q_c x = (x 0 - c)^2 + (x 1)^2 + (x 2)^2`
and scale `t_n = (n + 1 : ℝ)^2` on `X3 = Fin 3 → ℝ`. -/

/-- The shifted smooth transition profile `b0(t) = Real.smoothTransition (t - 1)` from 809. -/
noncomputable def b0 (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

/-- Polynomial squared Euclidean radius `Q_c(x) = (x 0 - c)^2 + (x 1)^2 + (x 2)^2` around `(c, 0, 0)`. -/
noncomputable def sqRadius (c : ℝ) (x : X3) : ℝ :=
  (x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- Scale sequence `t_n = (n + 1 : ℝ)^2`. -/
noncomputable def knotScale (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2

/-- Ambient smooth knot-excision mask `k_n(x) = b0(t_n * Q_c(x))`. -/
noncomputable def knotMask (c : ℝ) (n : ℕ) (x : X3) : ℝ :=
  b0 (knotScale n * sqRadius c x)

/-- Coordinate projection continuous linear map on `X3 = Fin 3 → ℝ`. -/
noncomputable def projCLM (i : Fin 3) : X3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

/-- Explicit Fréchet derivative of `sqRadius c` at `x : X3`. -/
noncomputable def sqRadiusFDeriv (c : ℝ) (x : X3) : X3 →L[ℝ] ℝ :=
  (2 * (x 0 - c)) • projCLM 0 + (2 * x 1) • projCLM 1 + (2 * x 2) • projCLM 2

theorem sqRadius_nonneg (c : ℝ) (x : X3) : 0 ≤ sqRadius c x := by
  unfold sqRadius
  linarith [sq_nonneg (x 0 - c), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem sqRadius_pos_of_height_pos (c : ℝ) {x : X3} (hx : 0 < x 2) : 0 < sqRadius c x := by
  unfold sqRadius
  have h2 : 0 < (x 2) ^ 2 := sq_pos_of_pos hx
  linarith [sq_nonneg (x 0 - c), sq_nonneg (x 1)]

theorem sqRadius_center (c : ℝ) : sqRadius c (![c, 0, 0] : X3) = 0 := by
  unfold sqRadius
  have h0 : ((![c, 0, 0] : X3) 0) = c := rfl
  have h1 : ((![c, 0, 0] : X3) 1) = 0 := rfl
  have h2 : ((![c, 0, 0] : X3) 2) = 0 := rfl
  rw [h0, h1, h2]
  ring

theorem knotScale_pos (n : ℕ) : 0 < knotScale n := by
  unfold knotScale
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact sq_pos_of_pos hn

theorem knotScale_nonneg (n : ℕ) : 0 ≤ knotScale n :=
  (knotScale_pos n).le

theorem nat_succ_le_knotScale (n : ℕ) : (n : ℝ) + 1 ≤ knotScale n := by
  unfold knotScale
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg (α := ℝ) n
  nlinarith

theorem sqRadius_contDiff (c : ℝ) : ContDiff ℝ ∞ (sqRadius c) := by
  unfold sqRadius
  have h0 : ContDiff ℝ ∞ (fun x : X3 => (x 0 - c) ^ 2) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).sub contDiff_const).pow 2
  have h1 : ContDiff ℝ ∞ (fun x : X3 => (x 1) ^ 2) :=
    (contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2
  have h2 : ContDiff ℝ ∞ (fun x : X3 => (x 2) ^ 2) :=
    (contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2
  exact (h0.add h1).add h2

theorem knotMask_contDiff (c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (knotMask c n) :=
  Input2HeightCutoffProfile165.profile_contDiff.comp
    (contDiff_const.mul (sqRadius_contDiff c))

theorem knotMask_bounds (c : ℝ) (n : ℕ) (x : X3) :
    0 ≤ knotMask c n x ∧ knotMask c n x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem abs_knotMask_le_one (c : ℝ) (n : ℕ) (x : X3) :
    |knotMask c n x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := knotMask_bounds c n x
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem knotMask_eq_zero_of_le_one (c : ℝ) (n : ℕ) {x : X3}
    (hx : knotScale n * sqRadius c x ≤ 1) : knotMask c n x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem knotMask_eq_one_of_two_le (c : ℝ) (n : ℕ) {x : X3}
    (hx : 2 ≤ knotScale n * sqRadius c x) : knotMask c n x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem isOpen_knotMask_zero_ball (c : ℝ) (n : ℕ) :
    IsOpen {x : X3 | knotScale n * sqRadius c x < 1} :=
  isOpen_lt (contDiff_const.mul (sqRadius_contDiff c)).continuous continuous_const

theorem center_mem_knotMask_zero_ball (c : ℝ) (n : ℕ) :
    (![c, 0, 0] : X3) ∈ {x : X3 | knotScale n * sqRadius c x < 1} := by
  show knotScale n * sqRadius c (![c, 0, 0] : X3) < 1
  rw [sqRadius_center, mul_zero]
  norm_num

theorem center_not_mem_tsupport_knotMask (c : ℝ) (n : ℕ) :
    (![c, 0, 0] : X3) ∉ tsupport (knotMask c n) := by
  rw [not_mem_tsupport_iff_eventuallyEq]
  filter_upwards [(isOpen_knotMask_zero_ball c n).mem_nhds
    (center_mem_knotMask_zero_ball c n)] with x hx
  exact knotMask_eq_zero_of_le_one c n (le_of_lt hx)

theorem hasFDerivAt_coord_sub_sq (i : Fin 3) (a : ℝ) (x : X3) :
    HasFDerivAt (fun y : X3 => (y i - a) ^ 2) ((2 * (x i - a)) • projCLM i) x := by
  have hd : HasDerivAt (fun s : ℝ => (s - a) ^ 2) (2 * (x i - a)) (x i) := by
    convert ((hasDerivAt_id (x i)).sub_const a).pow 2 using 1
    dsimp
    ring
  have hp : HasFDerivAt (fun y : X3 => y i) (projCLM i) x := hasFDerivAt_apply i x
  exact hd.comp_hasFDerivAt x hp

theorem hasFDerivAt_coord_sq (i : Fin 3) (x : X3) :
    HasFDerivAt (fun y : X3 => (y i) ^ 2) ((2 * x i) • projCLM i) x := by
  have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x i) (x i) := by
    convert (hasDerivAt_id (x i)).pow 2 using 1
    dsimp
    ring
  have hp : HasFDerivAt (fun y : X3 => y i) (projCLM i) x := hasFDerivAt_apply i x
  exact hd.comp_hasFDerivAt x hp

theorem hasFDerivAt_sqRadius (c : ℝ) (x : X3) :
    HasFDerivAt (sqRadius c) (sqRadiusFDeriv c x) x :=
  ((hasFDerivAt_coord_sub_sq 0 c x).add (hasFDerivAt_coord_sq 1 x)).add
    (hasFDerivAt_coord_sq 2 x)

theorem hasFDerivAt_knotMask (c : ℝ) (n : ℕ) (x : X3) :
    HasFDerivAt (knotMask c n)
      (deriv b0 (knotScale n * sqRadius c x) • (knotScale n • sqRadiusFDeriv c x)) x :=
  (Input2HeightCutoffProfile165.profile_differentiable _).hasDerivAt.comp_hasFDerivAt x
    ((hasFDerivAt_sqRadius c x).const_mul (knotScale n))

theorem fderiv_knotMask_apply (c : ℝ) (n : ℕ) (x v : X3) :
    fderiv ℝ (knotMask c n) x v =
      deriv b0 (knotScale n * sqRadius c x) *
        (knotScale n * sqRadiusFDeriv c x v) := by
  rw [(hasFDerivAt_knotMask c n x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem fderiv_knotMask_eq_zero_of_outside (c : ℝ) (n : ℕ) (x v : X3)
    (hx : knotScale n * sqRadius c x ≤ 1 ∨ 2 ≤ knotScale n * sqRadius c x) :
    fderiv ℝ (knotMask c n) x v = 0 := by
  rw [fderiv_knotMask_apply]
  unfold b0
  rcases hx with hle | hge
  · rw [Input2HeightCutoffProfile165.profile_deriv_eq_zero_of_le_one hle, zero_mul]
  · rw [Input2HeightCutoffProfile165.profile_deriv_eq_zero_of_two_le hge, zero_mul]

theorem abs_sqRadiusFDeriv_single_le (c : ℝ) (x : X3) (j : Fin 3) :
    |sqRadiusFDeriv c x (Pi.single j 1)| ≤ 2 * Real.sqrt (sqRadius c x) := by
  fin_cases j
  · dsimp
    have hval : sqRadiusFDeriv c x (Pi.single (0 : Fin 3) 1) = 2 * (x 0 - c) := by
      simp [sqRadiusFDeriv, projCLM]
    have hle : (x 0 - c) ^ 2 ≤ sqRadius c x := by
      unfold sqRadius
      linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have habs : |x 0 - c| ≤ Real.sqrt (sqRadius c x) := Real.abs_le_sqrt hle
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · dsimp
    have hval : sqRadiusFDeriv c x (Pi.single (1 : Fin 3) 1) = 2 * x 1 := by
      simp [sqRadiusFDeriv, projCLM]
    have hle : (x 1) ^ 2 ≤ sqRadius c x := by
      unfold sqRadius
      linarith [sq_nonneg (x 0 - c), sq_nonneg (x 2)]
    have habs : |x 1| ≤ Real.sqrt (sqRadius c x) := Real.abs_le_sqrt hle
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · dsimp
    have hval : sqRadiusFDeriv c x (Pi.single (2 : Fin 3) 1) = 2 * x 2 := by
      simp [sqRadiusFDeriv, projCLM]
    have hle : (x 2) ^ 2 ≤ sqRadius c x := by
      unfold sqRadius
      linarith [sq_nonneg (x 0 - c), sq_nonneg (x 1)]
    have habs : |x 2| ≤ Real.sqrt (sqRadius c x) := Real.abs_le_sqrt hle
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

theorem abs_fderiv_knotMask_single_le_mul_sqrt (c : ℝ) (n : ℕ) (x : X3) (j : Fin 3)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ t : ℝ, |deriv b0 t| ≤ D) :
    |fderiv ℝ (knotMask c n) x (Pi.single j 1)| ≤
      2 * D * (knotScale n * Real.sqrt (sqRadius c x)) := by
  rw [fderiv_knotMask_apply, abs_mul, abs_mul, abs_of_pos (knotScale_pos n)]
  have h1 : |deriv b0 (knotScale n * sqRadius c x)| ≤ D := hD _
  have h2 : |sqRadiusFDeriv c x (Pi.single j 1)| ≤ 2 * Real.sqrt (sqRadius c x) :=
    abs_sqRadiusFDeriv_single_le c x j
  have h3 : knotScale n * |sqRadiusFDeriv c x (Pi.single j 1)| ≤
      knotScale n * (2 * Real.sqrt (sqRadius c x)) :=
    mul_le_mul_of_nonneg_left h2 (knotScale_nonneg n)
  have h4 : |deriv b0 (knotScale n * sqRadius c x)| *
      (knotScale n * |sqRadiusFDeriv c x (Pi.single j 1)|) ≤
      D * (knotScale n * (2 * Real.sqrt (sqRadius c x))) :=
    mul_le_mul h1 h3 (mul_nonneg (knotScale_nonneg n) (abs_nonneg _)) hD0
  linarith

theorem abs_fderiv_knotMask_single_le_inv_radius (c : ℝ) (n : ℕ) {x : X3}
    (hx : 0 < x 2) (j : Fin 3) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ t : ℝ, |deriv b0 t| ≤ D) :
    |fderiv ℝ (knotMask c n) x (Pi.single j 1)| ≤
      (4 * D) / Real.sqrt (sqRadius c x) := by
  have hQpos : 0 < sqRadius c x := sqRadius_pos_of_height_pos c hx
  have hRpos : 0 < Real.sqrt (sqRadius c x) := Real.sqrt_pos.mpr hQpos
  by_cases h2 : 2 ≤ knotScale n * sqRadius c x
  · rw [fderiv_knotMask_eq_zero_of_outside c n x _ (Or.inr h2), abs_zero]
    exact div_nonneg (by linarith) hRpos.le
  · rw [le_div_iff₀ hRpos]
    have hlt : knotScale n * sqRadius c x ≤ 2 := (not_le.mp h2).le
    have hstep := abs_fderiv_knotMask_single_le_mul_sqrt c n x j hD0 hD
    have hmul : |fderiv ℝ (knotMask c n) x (Pi.single j 1)| * Real.sqrt (sqRadius c x) ≤
        (2 * D * (knotScale n * Real.sqrt (sqRadius c x))) * Real.sqrt (sqRadius c x) :=
      mul_le_mul_of_nonneg_right hstep hRpos.le
    have hsq : Real.sqrt (sqRadius c x) * Real.sqrt (sqRadius c x) = sqRadius c x :=
      Real.mul_self_sqrt (sqRadius_nonneg c x)
    have hid : (2 * D * (knotScale n * Real.sqrt (sqRadius c x))) * Real.sqrt (sqRadius c x) =
        2 * D * (knotScale n * sqRadius c x) := by
      calc (2 * D * (knotScale n * Real.sqrt (sqRadius c x))) * Real.sqrt (sqRadius c x)
          = 2 * D * (knotScale n * (Real.sqrt (sqRadius c x) * Real.sqrt (sqRadius c x))) := by ring
        _ = 2 * D * (knotScale n * sqRadius c x) := by rw [hsq]
    have hbound : 2 * D * (knotScale n * sqRadius c x) ≤ 4 * D := by
      have : 2 * D * (knotScale n * sqRadius c x) ≤ 2 * D * 2 :=
        mul_le_mul_of_nonneg_left hlt (by linarith)
      linarith
    linarith

theorem abs_fderiv_knotMask_single_le_global (c : ℝ) (n : ℕ) (x : X3) (j : Fin 3)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ t : ℝ, |deriv b0 t| ≤ D) :
    |fderiv ℝ (knotMask c n) x (Pi.single j 1)| ≤ 4 * D * ((n : ℝ) + 1) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases h2 : 2 ≤ knotScale n * sqRadius c x
  · rw [fderiv_knotMask_eq_zero_of_outside c n x _ (Or.inr h2), abs_zero]
    exact mul_nonneg (by linarith) hn0
  · have hlt : knotScale n * sqRadius c x ≤ 2 := (not_le.mp h2).le
    have hstep := abs_fderiv_knotMask_single_le_mul_sqrt c n x j hD0 hD
    set u : ℝ := ((n : ℝ) + 1) * Real.sqrt (sqRadius c x)
    have hu2 : u ^ 2 ≤ 2 := by
      have hsq : Real.sqrt (sqRadius c x) ^ 2 = sqRadius c x :=
        Real.sq_sqrt (sqRadius_nonneg c x)
      have heq : u ^ 2 = knotScale n * sqRadius c x := by
        calc u ^ 2 = ((n : ℝ) + 1) ^ 2 * Real.sqrt (sqRadius c x) ^ 2 := by ring
          _ = knotScale n * sqRadius c x := by rw [hsq]; rfl
      linarith
    have hu_le : u ≤ 2 := by linarith [sq_nonneg (u - 1)]
    have hprod : 2 * D * (knotScale n * Real.sqrt (sqRadius c x)) =
        (2 * D * ((n : ℝ) + 1)) * u := by
      unfold knotScale
      ring
    have hbound : (2 * D * ((n : ℝ) + 1)) * u ≤ (2 * D * ((n : ℝ) + 1)) * 2 :=
      mul_le_mul_of_nonneg_left hu_le (mul_nonneg (by linarith) hn0)
    linarith

theorem eventually_two_le_knotScale_mul_sqRadius (c : ℝ) {x : X3} (hx : 0 < x 2) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ knotScale n * sqRadius c x := by
  have hQ : 0 < sqRadius c x := sqRadius_pos_of_height_pos c hx
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / sqRadius c x)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hscale : 2 / sqRadius c x ≤ knotScale n := by
    linarith [nat_succ_le_knotScale n]
  exact (div_le_iff₀ hQ).mp hscale

theorem tendsto_knotMask_one (c : ℝ) {x : X3} (hx : 0 < x 2) :
    Tendsto (fun n : ℕ => knotMask c n x) atTop (nhds (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_two_le_knotScale_mul_sqRadius c hx] with n hn
  exact (knotMask_eq_one_of_two_le c n hn).symm

theorem tendsto_fderiv_knotMask_zero (c : ℝ) {x : X3} (hx : 0 < x 2) (j : Fin 3) :
    Tendsto (fun n : ℕ => fderiv ℝ (knotMask c n) x (Pi.single j 1)) atTop (nhds (0 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_two_le_knotScale_mul_sqRadius c hx] with n hn
  exact (fderiv_knotMask_eq_zero_of_outside c n x _ (Or.inr hn)).symm

theorem knot_excision_family (c : ℝ) :
    ∃ k : ℕ → X3 → ℝ, ∃ B : ℝ, 0 ≤ B ∧
      (∀ n : ℕ, ContDiff ℝ ∞ (k n) ∧
        (∀ x : X3, 0 ≤ k n x ∧ k n x ≤ 1) ∧
        (∃ C : ℝ, ∀ x : X3, |k n x| ≤ C ∧
          ∀ j : Fin 3, |fderiv ℝ (k n) x (Pi.single j 1)| ≤ C) ∧
        (![c, 0, 0] : X3) ∉ tsupport (k n)) ∧
      (∀ x : X3, 0 < x 2 →
        Tendsto (fun n : ℕ => k n x) atTop (nhds (1 : ℝ)) ∧
          ∀ j : Fin 3,
            Tendsto (fun n : ℕ => fderiv ℝ (k n) x (Pi.single j 1))
              atTop (nhds (0 : ℝ))) ∧
      (∀ (n : ℕ) (x : X3), 0 < x 2 → ∀ j : Fin 3,
        |fderiv ℝ (k n) x (Pi.single j 1)| ≤
          B / Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) := by
  obtain ⟨D, hD0, hD⟩ := Input2HeightCutoffProfile165.profile_deriv_bound
  refine ⟨knotMask c, 4 * D, by linarith, ?_, ?_, ?_⟩
  · intro n
    have hn0 : (0 : ℝ) ≤ 4 * D * ((n : ℝ) + 1) :=
      mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨knotMask_contDiff c n, knotMask_bounds c n,
      ⟨1 + 4 * D * ((n : ℝ) + 1), fun x => ⟨?_, fun j => ?_⟩⟩,
      center_not_mem_tsupport_knotMask c n⟩
    · exact (abs_knotMask_le_one c n x).trans (by linarith)
    · exact (abs_fderiv_knotMask_single_le_global c n x j hD0 hD).trans (by linarith)
  · intro x hx
    exact ⟨tendsto_knotMask_one c hx, fun j => tendsto_fderiv_knotMask_zero c hx j⟩
  · intro n x hx j
    exact abs_fderiv_knotMask_single_le_inv_radius c n hx j hD0 hD

/-! Equality-face and nonconstancy corollaries. -/

/-- Equality face `knotScale n * sqRadius c x = 1` of the coordinate-derivative vanishing. -/
theorem fderiv_knotMask_zero_at_lower_face (c : ℝ) (n : ℕ) (x : X3) (j : Fin 3)
    (hx : knotScale n * sqRadius c x = 1) :
    fderiv ℝ (knotMask c n) x (Pi.single j 1) = 0 :=
  fderiv_knotMask_eq_zero_of_outside c n x (Pi.single j 1) (Or.inl hx.le)

/-- Equality face `knotScale n * sqRadius c x = 2` of the coordinate-derivative vanishing. -/
theorem fderiv_knotMask_zero_at_upper_face (c : ℝ) (n : ℕ) (x : X3) (j : Fin 3)
    (hx : knotScale n * sqRadius c x = 2) :
    fderiv ℝ (knotMask c n) x (Pi.single j 1) = 0 :=
  fderiv_knotMask_eq_zero_of_outside c n x (Pi.single j 1) (Or.inr hx.ge)

/-- Non-vacuity: for every `c` and `n`, `knotMask c n` vanishes at `![c, 0, 0]` and equals `1` at `![c, 0, 2]`. -/
theorem knotMask_nonconstant (c : ℝ) (n : ℕ) :
    knotMask c n (![c, 0, 0] : X3) = 0 ∧ knotMask c n (![c, 0, 2] : X3) = 1 := by
  refine ⟨?_, ?_⟩
  · apply knotMask_eq_zero_of_le_one
    rw [sqRadius_center, mul_zero]
    norm_num
  · apply knotMask_eq_one_of_two_le
    have hsq : sqRadius c (![c, 0, 2] : X3) = 4 := by
      unfold sqRadius
      have h0 : ((![c, 0, 2] : X3) 0) = c := rfl
      have h1 : ((![c, 0, 2] : X3) 1) = 0 := rfl
      have h2 : ((![c, 0, 2] : X3) 2) = 2 := rfl
      rw [h0, h1, h2]
      ring
    rw [hsq]
    have h1 : (1 : ℝ) ≤ knotScale n := by
      linarith [nat_succ_le_knotScale n, Nat.cast_nonneg (α := ℝ) n]
    linarith

end Input2KnotExcision198
