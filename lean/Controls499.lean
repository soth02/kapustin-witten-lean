import Bootstrap499
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option autoImplicit false
noncomputable section
namespace KWE2499
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467
open scoped ContDiff Topology
open Filter Set

noncomputable def cusp (x : ℝ) : ℝ := |x| * x

theorem cusp_hasDeriv (x : ℝ) : HasDerivAt cusp (2*|x|) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := (hasDerivAt_neg x).mul (hasDerivAt_id x)
    have he : (fun y : ℝ => -y*y) =ᶠ[nhds x] cusp := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [cusp, abs_of_neg (Set.mem_Iio.mp hy)]
    convert h.congr_of_eventuallyEq he.symm using 1 <;> simp [abs_of_neg hx] <;> ring
  · subst x
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have ht : Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      by simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    convert ht.congr' ?_ using 1 <;> try simp only [abs_zero, mul_zero]
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [cusp, smul_eq_mul, ht0, mul_comm, mul_left_comm]
    field_simp
    <;> ring
  · have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have he : (fun y : ℝ => y*y) =ᶠ[nhds x] cusp := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [cusp, abs_of_pos (Set.mem_Ioi.mp hy)]
    convert h.congr_of_eventuallyEq he.symm using 1 <;> simp [abs_of_pos hx] <;> ring

theorem cusp_deriv : deriv cusp = fun x : ℝ => 2*|x| := by
  funext x
  exact (cusp_hasDeriv x).deriv

theorem cusp_C1 : ContDiff ℝ 1 cusp := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (cusp_hasDeriv x).differentiableAt, ?_⟩
  rw [cusp_deriv]
  fun_prop

-- Proof adapted from pinned Mathlib Analysis/Calculus/Deriv/Abs.lean:180-188.
theorem abs_not_differentiable_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro h
  have h1 : deriv abs (0 : ℝ) = 1 :=
    (uniqueDiffOn_Ici _ _ Set.left_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun _ h => abs_of_nonneg h) Set.left_mem_Ici
  have h2 : deriv abs (0 : ℝ) = -1 :=
    (uniqueDiffOn_Iic _ _ Set.right_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ h => abs_of_nonpos h) Set.right_mem_Iic
  linarith

theorem cusp_not_C2_at_zero : ¬ ContDiffAt ℝ 2 cusp 0 := by
  intro h
  have hd : ContDiffAt ℝ 1 (deriv cusp) 0 := by
    exact (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  have ha := (hd.differentiableAt (by norm_num)).const_mul (1/2 : ℝ)
  rw [cusp_deriv] at ha
  apply abs_not_differentiable_zero
  convert ha using 1
  ext x
  ring

theorem C1_import_boundary (h1 : E1Lean) (hc : E2c491) (hd : E2d491)
    (hcal : HolderCalculus491) :
    (∃ u : Point → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) u scalarHalfSpace ∧
      (∀ p ∈ scalarHalfSpace, residual u p = 0)) ∧
    (∃ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d ∧ ScalarData d) := by
  obtain ⟨u, hu, heq, hs⟩ := h1 KWDataExist212.scal KWBarrier437.upper
    coefficient_smooth pinned_barrier_hyp
  exact ⟨⟨u, e2Lean_of_E2cd hc hd hcal u coefficient_smooth hu heq, heq⟩,
    scalarData_of_E1cd h1 hc hd hcal⟩

-- This is only a same-proof converse test, not a proof of logical nonimplication.
theorem C4_converse_not_definitional (h : E2Lean) : True := by
  fail_if_success exact (show E2c491 from h)
  trivial
theorem cusp_second_pos : deriv (deriv cusp) (1 : ℝ) = 2 := by
  have he : deriv cusp =ᶠ[nhds (1 : ℝ)] (fun y : ℝ => 2*y) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
    simp [cusp_deriv, abs_of_pos (Set.mem_Ioi.mp hy)]
  simpa using (((hasDerivAt_id (1 : ℝ)).const_mul 2).congr_of_eventuallyEq he).deriv

theorem cusp_second_neg : deriv (deriv cusp) (-1 : ℝ) = -2 := by
  have he : deriv cusp =ᶠ[nhds (-1 : ℝ)] (fun y : ℝ => 2*(-y)) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy
    simp [cusp_deriv, abs_of_neg (Set.mem_Iio.mp hy)]
  simpa using (((hasDerivAt_neg (-1 : ℝ)).const_mul 2).congr_of_eventuallyEq he).deriv

theorem constant_C2 : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) := contDiff_const

theorem localCH_zero (k : ℕ) : LocalCH k (fun _ : Point => (0 : ℝ)) := by
  intro a r hr hH
  refine ⟨contDiffOn_const, ?_⟩
  intro j hj
  refine ⟨0, le_rfl, ?_⟩
  intro p hp q hq
  simp only [iteratedFDeriv_zero_fun, Pi.zero_apply, sub_self, norm_zero, zero_mul, le_refl]
end KWE2499
