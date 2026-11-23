import Input1CutCore072
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 MeasureTheory Filter Set
open scoped ContDiff Topology BigOperators
namespace Input1StepACutoff

def chi (ε t : ℝ) : ℝ := Real.smoothTransition (t / ε - 1)

theorem chi_nonneg (ε t : ℝ) : 0 ≤ chi ε t := Real.smoothTransition.nonneg _
theorem chi_le_one (ε t : ℝ) : chi ε t ≤ 1 := Real.smoothTransition.le_one _
theorem chi_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε) : chi ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hε).mpr ht))
theorem chi_one {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε ≤ t) : chi ε t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := (le_div_iff₀ hε).mpr ht
  linarith
theorem chi_smooth (ε : ℝ) : ContDiff ℝ ∞ (chi ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)

theorem chi_deriv_off {ε t : ℝ} (hε : 0 < ε) (ht : t ∉ Icc ε (2 * ε)) :
    deriv (chi ε) t = 0 := by
  rcases lt_or_ge t ε with hl | hl
  · have e : chi ε =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hl] with x hx using chi_zero hε hx.le
    simpa using e.deriv_eq
  · have hu : 2 * ε < t := lt_of_not_ge (fun h => ht ⟨hl,h⟩)
    have e : chi ε =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hu] with x hx using chi_one hε hx.le
    simpa using e.deriv_eq

theorem exists_chi_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 < ε → ∀ t : ℝ,
    |deriv (chi ε) t| ≤ C / ε := by
  have hc : Continuous (fun x : ℝ => |deriv Real.smoothTransition x|) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 _).continuous_deriv (by norm_num)).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hc.continuousOn
  refine ⟨_, abs_nonneg (deriv Real.smoothTransition x), ?_⟩
  intro ε hε t
  by_cases ht : t ∈ Icc ε (2*ε)
  · have hi : t / ε - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact sub_nonneg.mpr ((one_le_div hε).mpr ht.1)
      · have := (div_le_iff₀ hε).mpr ht.2
        linarith
    have ha := ((hasDerivAt_id t).div_const ε).sub_const 1
    have hd := ((Real.smoothTransition.contDiff.differentiable (n := (1 : ℕ∞)) (by norm_num))
      (t / ε - 1)).hasDerivAt.comp t ha
    change |deriv (Real.smoothTransition ∘ (fun x : ℝ => id x / ε - 1)) t| ≤ _
    rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (hmax hi) (inv_nonneg.mpr hε.le)
  · rw [chi_deriv_off hε ht, abs_zero]
    exact div_nonneg (abs_nonneg _) hε.le

def collar (ε : ℝ) : Set Sphere := {p | ε ≤ tau p ∧ tau p ≤ 2 * ε}
theorem collar_measurable (ε : ℝ) : MeasurableSet (collar ε) :=
  (measurableSet_le measurable_const continuous_tau.measurable).inter
    (measurableSet_le continuous_tau.measurable measurable_const)

def coefficient (θ : ℝ → ℝ) (p : Sphere) (j : Fin 3) : ℝ :=
  deriv θ (tau p) * (tangentProjection p (sigma j)) 2

theorem component (p : Sphere) (j : Fin 3) :
    (tangentProjection p (sigma j)) 2 = (if j = 2 then 1 else 0) - p.val j * tau p := by
  simp [tangentProjection, sigma, EuclideanSpace.inner_single_right, EuclideanSpace.single_apply,
    tau, eq_comm]

private theorem unit_sq (p : Sphere) : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
  have h : ‖p.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hh := congrArg (fun a : ℝ => a ^ 2) h
  change ‖p.val‖ ^ 2 = 1 ^ 2 at hh
  rw [PiLp.norm_sq_eq_of_L2] at hh
  simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow] using hh

theorem coefficient_tangent (θ : ℝ → ℝ) (p : Sphere) :
    (∑ j : Fin 3, p.val j * coefficient θ p j) = 0 := by
  simp [coefficient, component, Fin.sum_univ_three, tau]
  linear_combination -(deriv θ (p.val 2) * p.val 2) * unit_sq p

theorem coefficient_sq_sum (θ : ℝ → ℝ) (p : Sphere) :
    (∑ j : Fin 3, coefficient θ p j ^ 2) = deriv θ (tau p) ^ 2 * (1 - tau p ^ 2) := by
  simp [coefficient, component, Fin.sum_univ_three, tau]
  linear_combination (deriv θ (p.val 2) ^ 2 * p.val 2 ^ 2) * unit_sq p

def error (θ : ℝ → ℝ) (g : Sphere → V) (p : Sphere) : ℝ :=
  ∑ j : Fin 3, ‖coefficient θ p j • g p‖ ^ 2

theorem error_eq (θ : ℝ → ℝ) (g : Sphere → V) (p : Sphere) :
    error θ g p = deriv θ (tau p) ^ 2 * (1 - tau p ^ 2) * ‖g p‖ ^ 2 := by
  unfold error
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul, coefficient_sq_sum]

theorem error_le_indicator (θ : ℝ → ℝ) (g : Sphere → V) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc ε (2 * ε), |deriv θ t| ≤ C / ε)
    (ho : ∀ t ∉ Icc ε (2 * ε), deriv θ t = 0) (p : Sphere) :
    error θ g p ≤ (4 * C ^ 2) * (collar ε).indicator (fun q => ‖(tau q)⁻¹ • g q‖ ^ 2) p := by
  by_cases hp : p ∈ collar ε
  · rw [indicator_of_mem hp, error_eq]
    have ht : tau p ∈ Icc ε (2 * ε) := hp
    have htpos := lt_of_lt_of_le hε ht.1
    have h1 := mul_le_mul_of_nonneg_left (show 1 - tau p ^ 2 ≤ 1 by nlinarith [sq_nonneg (tau p)]) (sq_nonneg (deriv θ (tau p)))
    have h2 := (sq_le_sq₀ (abs_nonneg (deriv θ (tau p))) (div_nonneg hC hε.le)).2 (hb _ ht)
    rw [sq_abs] at h2
    have h3 : C / ε ≤ 2*C / tau p := by
      rw [div_le_div_iff₀ hε htpos]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hC]
    have h4 := (sq_le_sq₀ (div_nonneg hC hε.le) (div_nonneg (by linarith) htpos.le)).2 h3
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
    calc
      _ ≤ (2*C / tau p)^2 * ‖g p‖^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (h1.trans (by simpa using h2)).trans h4
      _ = _ := by ring
  · rw [indicator_of_not_mem hp, mul_zero, error_eq, ho _ hp]; simp

theorem integral_error_le (θ : ℝ → ℝ) (g : Sphere → V) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc ε (2 * ε), |deriv θ t| ≤ C / ε)
    (ho : ∀ t ∉ Icc ε (2 * ε), deriv θ t = 0)
    (he : AEStronglyMeasurable (error θ g) area)
    (hw : Integrable (fun p => ‖(tau p)⁻¹ • g p‖ ^ 2) area) :
    (∫ p, error θ g p ∂area) ≤ 4 * C ^ 2 *
      ∫ p in collar ε, ‖(tau p)⁻¹ • g p‖ ^ 2 ∂area := by
  let w : Sphere → ℝ := fun p => ‖(tau p)⁻¹ • g p‖ ^ 2
  have hbound := error_le_indicator θ g hε hC hb ho
  have hi := (hw.indicator (collar_measurable ε)).const_mul (4*C^2)
  have hnonneg (p : Sphere) : 0 ≤ error θ g p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hge := hi.mono' he (ae_of_all area (fun p => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg p)] using hbound p))
  calc
    _ ≤ ∫ p, 4*C^2 * (collar ε).indicator w p ∂area :=
      integral_mono hge hi hbound
    _ = _ := by rw [integral_const_mul, integral_indicator (collar_measurable ε)]


/-- On upper area the Hardy density also supplies measurability of the unweighted norm. -/
theorem error_measurable_of_hardy (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (g : Sphere → V)
    (hw : Integrable (fun p => ‖(tau p)⁻¹ • g p‖ ^ 2) area) :
    AEStronglyMeasurable (error θ g) area := by
  let w := fun p : Sphere => ‖(tau p)⁻¹ • g p‖ ^ 2
  have hm : AEStronglyMeasurable (fun p : Sphere => tau p ^ 2 * w p) area :=
    (continuous_tau.pow 2).aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hn : AEStronglyMeasurable (fun p : Sphere => ‖g p‖ ^ 2) area := by
    apply hm.congr
    filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
    have ht : 0 < tau p := hp
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    field_simp
  have hk : Continuous (fun p : Sphere => deriv θ (tau p) ^ 2 * (1 - tau p ^ 2)) :=
    (((hθ.continuous_deriv (by norm_num)).comp continuous_tau).pow 2).mul
      (continuous_const.sub (continuous_tau.pow 2))
  exact (hk.aestronglyMeasurable.mul hn).congr (ae_of_all _ (fun p => (error_eq θ g p).symm))

/-- A single finite constant works for every scale and every projected trace with finite Hardy density. -/
theorem uniform_integral_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 < ε → ∀ g : Sphere → V,
    Integrable (fun p => ‖(tau p)⁻¹ • g p‖ ^ 2) area →
    (∫ p, error (chi ε) g p ∂area) ≤ 4 * C ^ 2 *
      ∫ p in collar ε, ‖(tau p)⁻¹ • g p‖ ^ 2 ∂area := by
  obtain ⟨C, hC, hb⟩ := exists_chi_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε g hw
  exact integral_error_le _ _ hε hC (fun t _ => hb ε hε t) (fun _ => chi_deriv_off hε)
    (error_measurable_of_hardy _ ((chi_smooth ε).of_le (by norm_num)) g hw) hw

end Input1StepACutoff

