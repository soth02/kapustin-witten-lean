import A3CoreIBP
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace KWA3HalfSpaceCutoff
open KWTargetPerturbation KWTargetEnergy KWStaticKWAlgebra MeasureTheory Set Filter Metric
open scoped ContDiff Topology

def outer : ContDiffBump (0 : Point) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def scale (n : ℕ) : ℝ := n+1
def cutoff (n : ℕ) (p : Point) : ℝ :=
  Real.smoothTransition (scale n * p 3 - 1) * outer ((scale n)⁻¹ • p)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (cutoff n) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 3)).sub contDiff_const)).mul
      (outer.contDiff.comp (contDiff_const.smul contDiff_id))

theorem cutoff_bounds (n : ℕ) (p : Point) : 0 ≤ cutoff n p ∧ cutoff n p ≤ 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) outer.nonneg,
    mul_le_one₀ (Real.smoothTransition.le_one _) outer.nonneg outer.le_one⟩

theorem cutoff_support (n : ℕ) : tsupport (cutoff n) ⊆
    closedBall (0 : Point) (2*scale n) ∩ {p | (scale n)⁻¹ ≤ p 3} := by
  apply closure_minimal
  · intro p hp
    have hne : cutoff n p ≠ 0 := hp
    have ht : Real.smoothTransition (scale n*p 3-1) ≠ 0 :=
      fun h => hne (by simp [cutoff,h])
    have ho : outer ((scale n)⁻¹ • p) ≠ 0 := fun h => hne (by simp [cutoff,h])
    have hy : 0 < scale n*p 3-1 := lt_of_not_ge (fun h => ht (Real.smoothTransition.zero_of_nonpos h))
    have hb : ‖(scale n)⁻¹ • p‖ < 2 := by
      have hmem : (scale n)⁻¹ • p ∈ Function.support (outer : Point → ℝ) := ho
      rw [outer.support_eq] at hmem
      simpa [outer,mem_ball,dist_eq_norm] using hmem
    have hn := scale_pos n
    simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn] at hb
    constructor
    · rw [mem_closedBall,dist_zero_right]
      have := (inv_mul_lt_iff₀ hn).mp hb
      linarith
    · change (scale n)⁻¹ ≤ p 3
      rw [inv_eq_one_div]
      exact (div_le_iff₀ hn).mpr (by nlinarith)
  · exact isClosed_closedBall.inter (isClosed_le continuous_const (continuous_apply 3))

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  (isCompact_closedBall (0 : Point) (2*scale n)).of_isClosed_subset
    (isClosed_tsupport _) (fun _ h => (cutoff_support n h).1)

theorem cutoff_support_halfSpace (n : ℕ) : tsupport (cutoff n) ⊆ halfSpace := by
  intro p hp
  exact (inv_pos.mpr (scale_pos n)).trans_le (cutoff_support n hp).2

theorem cutoff_local_one (n : ℕ) (p : Point) (hy : 2 < scale n*p 3)
    (hn : ‖p‖ < scale n) : cutoff n =ᶠ[𝓝 p] (fun _ => 1) := by
  have hy' : {q : Point | 2 < scale n*q 3} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 3))).mem_nhds hy
  have hn' : {q : Point | ‖q‖ < scale n} ∈ 𝓝 p :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hn
  have he : ∀ᶠ q in 𝓝 p, 2 < scale n*q 3 ∧ ‖q‖ < scale n :=
    Filter.Eventually.and hy' hn'
  filter_upwards [he] with q hq
  have ht : Real.smoothTransition (scale n*q 3-1)=1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hq.1])
  have hb : outer ((scale n)⁻¹ • q)=1 := by
    apply outer.one_of_mem_closedBall
    change dist ((scale n)⁻¹ • q) 0 ≤ 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (scale_pos n)]
    exact le_of_lt ((inv_mul_lt_iff₀ (scale_pos n)).mpr (by simpa using hq.2))
  simp [cutoff,ht,hb]

theorem eventually_local_one (p : Point) (hp : p ∈ halfSpace) :
    ∀ᶠ n : ℕ in atTop, cutoff n =ᶠ[𝓝 p] (fun _ => 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2 / p 3) ‖p‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNp : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbig : max (2 / p 3) ‖p‖ < scale n := by unfold scale; linarith
  apply cutoff_local_one
  · have hy : 0 < p 3 := hp
    exact (div_lt_iff₀ hy).mp ((le_max_left _ _).trans_lt hbig)
  · exact (le_max_right _ _).trans_lt hbig

theorem eventually_one (p : Point) (hp : p ∈ halfSpace) :
    ∀ᶠ n : ℕ in atTop, cutoff n p = 1 :=
  (eventually_local_one p hp).mono (fun _ h => h.eq_of_nhds)

theorem eventually_derivative_zero (p : Point) (hp : p ∈ halfSpace) (i : Fin 4) :
    ∀ᶠ n : ℕ in atTop, KWStaticKWDerivatives.coordDeriv (cutoff n) p i = 0 := by
  filter_upwards [eventually_local_one p hp] with n hn
  rw [show KWStaticKWDerivatives.coordDeriv (cutoff n) p i =
      fderiv ℝ (cutoff n) p (coordinateVector i) from
    congrFun (KWA3CoreIBP.D_eq_fderiv (cutoff n) (cutoff_smooth n) i) p]
  rw [hn.fderiv_eq]
  simp

private theorem transition_derivative_zero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  by_cases h : x < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds h] with t ht
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    rw [he.deriv_eq]
    simp
  · have hx1 : 1 < x := by simp only [mem_Icc,not_and_or,not_le] at hx; rcases hx with h0|h1; contradiction; exact h1
    have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [Ioi_mem_nhds hx1] with t ht
      exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
    rw [he.deriv_eq]
    simp

private theorem derivative_bounds : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    (∀ x, |deriv Real.smoothTransition x| ≤ A) ∧
    (∀ p : Point, ‖fderiv ℝ (outer : Point → ℝ) p‖ ≤ B) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).continuous_deriv (by simp)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  have hb : Continuous (fderiv ℝ (outer : Point → ℝ)) :=
    (contDiff_infty_iff_fderiv.mp outer.contDiff).2.continuous
  obtain ⟨B,hB⟩ := outer.hasCompactSupport.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨max A 0,max B 0,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hA x hx).trans (le_max_left _ _)
    · rw [transition_derivative_zero x hx,abs_zero]; exact le_max_right _ _
  · intro p
    by_cases hp : p ∈ tsupport (outer : Point → ℝ)
    · exact (hB p hp).trans (le_max_left _ _)
    · rw [fderiv_of_not_mem_tsupport ℝ hp,norm_zero]; exact le_max_right _ _

private theorem cutoff_derivative_formula (n : ℕ) (p : Point) (i : Fin 4) :
    KWStaticKWDerivatives.coordDeriv (cutoff n) p i =
      deriv Real.smoothTransition (scale n*p 3-1) * (scale n * coordinateVector i 3) *
        outer ((scale n)⁻¹ • p) +
      Real.smoothTransition (scale n*p 3-1) * (scale n)⁻¹ *
        fderiv ℝ (outer : Point → ℝ) ((scale n)⁻¹ • p) (coordinateVector i) := by
  have hl : HasDerivAt (fun t : ℝ => Function.update p i t) (coordinateVector i) (p i) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j=i
    · subst j; simpa [coordinateVector] using hasDerivAt_id (p i)
    · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p i) (p j)
  have ha := ((hasDerivAt_pi.mp hl) 3).const_mul (scale n)
  have ht := ((Real.smoothTransition.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).differentiable (by simp)
    (scale n*Function.update p i (p i) 3-1)).hasDerivAt.comp (p i) (ha.sub_const 1)
  have hb := ((outer.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) _).differentiable (by simp) ((scale n)⁻¹ • p)).hasFDerivAt.comp_hasDerivAt_of_eq
    (p i) (hl.const_smul (scale n)⁻¹) (by simp)
  have hprod := ht.mul hb
  simpa [KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice,cutoff,
    map_smul,smul_eq_mul,mul_assoc] using hprod.deriv

private theorem coordinateVector_norm_le (i : Fin 4) : ‖coordinateVector i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro j
  by_cases h : j=i <;> simp [coordinateVector,Pi.single_apply,h]

theorem cutoff_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : Point),
    p ∈ halfSpace → ∀ i : Fin 4,
      p 3 * |KWStaticKWDerivatives.coordDeriv (cutoff n) p i| ≤ C := by
  obtain ⟨A,B,hA,hB,hTA,hOB⟩ := derivative_bounds
  refine ⟨2*A+2*B,by positivity,?_⟩
  intro n p hp i
  have hy : 0 < p 3 := hp
  have hr := scale_pos n
  have hi : 0 < (scale n)⁻¹ := inv_pos.mpr hr
  have hei : |coordinateVector i 3| ≤ 1 :=
    (norm_le_pi_norm (coordinateVector i) 3).trans (coordinateVector_norm_le i)
  have hob : |outer ((scale n)⁻¹ • p)| ≤ 1 := by
    rw [abs_of_nonneg outer.nonneg]; exact outer.le_one
  have htr : |Real.smoothTransition (scale n*p 3-1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have first : p 3 * |deriv Real.smoothTransition (scale n*p 3-1) *
      (scale n*coordinateVector i 3) * outer ((scale n)⁻¹ • p)| ≤ 2*A := by
    by_cases hz : deriv Real.smoothTransition (scale n*p 3-1)=0
    · simp [hz]; positivity
    have hx : scale n*p 3-1 ∈ Icc (0 : ℝ) 1 := by
      by_contra hn; exact hz (transition_derivative_zero _ hn)
    have hab : |deriv Real.smoothTransition (scale n*p 3-1) *
        (scale n*coordinateVector i 3) * outer ((scale n)⁻¹ • p)| ≤ A*scale n := by
      calc
        _ = |deriv Real.smoothTransition (scale n*p 3-1)| *
          (scale n*|coordinateVector i 3|) * |outer ((scale n)⁻¹ • p)| := by
            rw [abs_mul,abs_mul,abs_mul,abs_of_pos hr]
        _ ≤ A*(scale n*1)*1 := by gcongr; exact hTA _
        _ = A*scale n := by ring
    calc
      _ ≤ p 3*(A*scale n) := mul_le_mul_of_nonneg_left hab hy.le
      _ ≤ 2*A := by nlinarith [mul_nonneg hA (show 0 ≤ 2-scale n*p 3 by linarith [hx.2])]
  have second : p 3 * |Real.smoothTransition (scale n*p 3-1) * (scale n)⁻¹ *
      fderiv ℝ (outer : Point → ℝ) ((scale n)⁻¹ • p) (coordinateVector i)| ≤ 2*B := by
    by_cases hz : fderiv ℝ (outer : Point → ℝ) ((scale n)⁻¹ • p)=0
    · simp [hz]; positivity
    have hx : (scale n)⁻¹ • p ∈ tsupport (outer : Point → ℝ) := by
      by_contra hn; exact hz (fderiv_of_not_mem_tsupport ℝ hn)
    rw [outer.tsupport_eq] at hx
    have hn : ‖(scale n)⁻¹ • p‖ ≤ 2 := by simpa [outer,mem_closedBall,dist_zero_right] using hx
    have heval : |fderiv ℝ (outer : Point → ℝ) ((scale n)⁻¹ • p) (coordinateVector i)| ≤ B := by
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (coordinateVector_norm_le i) (norm_nonneg _))).trans
          (by simpa using hOB ((scale n)⁻¹ • p))
    have hyi : p 3*(scale n)⁻¹ ≤ 2 := by
      have h := (norm_le_pi_norm ((scale n)⁻¹ • p) 3).trans hn
      simpa [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos hi,abs_of_pos hr,abs_of_pos hy,mul_comm] using h
    have hab : |Real.smoothTransition (scale n*p 3-1) * (scale n)⁻¹ *
        fderiv ℝ (outer : Point → ℝ) ((scale n)⁻¹ • p) (coordinateVector i)| ≤ (scale n)⁻¹*B := by
      rw [abs_mul,abs_mul,abs_of_pos hi]
      calc
        _ ≤ 1*(scale n)⁻¹*B := by gcongr
        _ = (scale n)⁻¹*B := by ring
    calc
      _ ≤ p 3*((scale n)⁻¹*B) := mul_le_mul_of_nonneg_left hab hy.le
      _ ≤ 2*B := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hyi)]
  rw [cutoff_derivative_formula]
  calc
    _ ≤ p 3*(|deriv Real.smoothTransition (scale n*p 3-1) *
        (scale n*coordinateVector i 3) * outer ((scale n)⁻¹ • p)| +
      |Real.smoothTransition (scale n*p 3-1) * (scale n)⁻¹ *
        fderiv ℝ (outer : Point → ℝ) ((scale n)⁻¹ • p) (coordinateVector i)|) :=
      mul_le_mul_of_nonneg_left (abs_add _ _) hy.le
    _ ≤ 2*A+2*B := by nlinarith

theorem cutoff_tendsto (p : Point) (hp : p ∈ halfSpace) :
    Tendsto (fun n : ℕ => cutoff n p) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_one p hp).mono (fun _ h => h.symm))

/-- The lower-face factor genuinely removes the boundary, including the origin. -/
theorem cutoff_origin (n : ℕ) : cutoff n (0 : Point) = 0 := by
  have ht : Real.smoothTransition (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hb : outer (0 : Point) = 1 := outer.one_of_mem_closedBall (by simp [outer])
  simp [cutoff,ht,hb]

end KWA3HalfSpaceCutoff
