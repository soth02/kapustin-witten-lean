import Input3SmoothPeriodicTests
import Input3SeparatedKernel

set_option autoImplicit false
open MeasureTheory Set Input3PeriodicCubeFTC CubeOrthogonality1160
open scoped ContDiff BigOperators

namespace Input3SmoothPeriodicTests

abbrev Family := ℝ × Space → ℂ
noncomputable def jointPD (j : Fin 3) (F : Family) (p : ℝ × Space) : ℂ :=
  fderiv ℝ F p (0, Pi.single j 1)

theorem smooth_jointPD (j : Fin 3) {F : Family} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jointPD j F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_height {F : Family} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (heightDerivative F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_slice {F : Family} (hF : ContDiff ℝ ∞ F) (y : ℝ) :
    ContDiff ℝ ∞ (fun x : Space => F (y,x)) := hF.comp (contDiff_const.prodMk contDiff_id)

theorem pd_slice {F : Family} (hF : ContDiff ℝ ∞ F) (j : Fin 3) (y : ℝ) (x : Space) :
    pd j (fun r => F (y,r)) x = jointPD j F (y,x) := by
  have h := ((hF.differentiable (by simp) (y,x)).hasFDerivAt).comp x
    ((hasFDerivAt_const (𝕜 := ℝ) y x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun L : Space →L[ℝ] ℂ => L (Pi.single j 1)) h.fderiv

theorem periodic_height {F : Family} (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) (y : ℝ) :
    Periodic (fun r => heightDerivative F (y,r)) := by
  intro x j
  let T : ℝ × Space := (0,Pi.single j 6)
  have he : (fun p : ℝ × Space => F (p+T)) = F := by
    funext p
    rcases p with ⟨s,r⟩
    change F (s+0,r+Pi.single j 6) = F (s,r)
    simpa using hP s r j
  have hh := ((hF.differentiable (by simp) ((y,x)+T)).hasFDerivAt).comp (y,x)
    ((hasFDerivAt_id (y,x)).add_const T)
  change HasFDerivAt (fun p : ℝ × Space => F (p+T)) _ (y,x) at hh
  rw [he] at hh
  simpa [T,heightDerivative] using
    congrArg (fun L : (ℝ × Space) →L[ℝ] ℂ => L (1,0)) hh.fderiv.symm

theorem jet (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun x => F (y,x)))
    (j : Fin 3) (N : ℕ) :
    ∃ G : Family, ContDiff ℝ ∞ G ∧ (∀ y, Periodic (fun x => G (y,x))) ∧
      ∀ y n, coefficient (fun x => G (y,x)) n =
        (-frequency n j)^N * coefficient (fun x => F (y,x)) n := by
  induction N with
  | zero => exact ⟨F,hF,hP,fun _ _ => by simp⟩
  | succ N ih =>
    obtain ⟨G,hG,hGP,hc⟩ := ih
    have hs (y : ℝ) : (fun x => jointPD j G (y,x)) = pd j (fun x => G (y,x)) :=
      funext (fun x => (pd_slice hG j y x).symm)
    refine ⟨jointPD j G,smooth_jointPD j hG,fun y => ?_,fun y n => ?_⟩
    · rw [hs]; exact periodic_partial j (smooth_slice hG y) (hGP y)
    · rw [hs,coefficient_pd (smooth_slice hG y) (hGP y),hc,pow_succ]; ring

theorem finite_cube : volume (Q 3) < ⊤ :=
  lt_of_le_of_lt (measure_mono (Q_subset 3))
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc)).measure_lt_top

theorem phase_norm (n : Lattice) (r : Space) : ‖phase 3 n r‖ = 1 := by
  rw [← Input3SeparatedKernel.phase_eq]
  exact Input3SeparatedKernel.phase_norm r n

theorem bounded_coeff (F : Family) (hF : Continuous F) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc a b, ∀ n, ‖coefficient (fun x => F (y,x)) n‖ ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := a) (b := b) |>.prod
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := (-3:ℝ)) (b := 3)))).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨‖(1/216:ℂ)‖ * ((max B 0) * volume.real (Q 3)), by positivity, ?_⟩
  intro y hy n
  rw [coefficient,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_setIntegral_le_of_norm_le_const finite_cube (fun x hx => by
    rw [norm_mul,phase_norm,one_mul]; exact (hB (y,x) ⟨hy,Q_subset 3 hx⟩).trans (le_max_left _ _))

theorem bound_direction (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun x => F (y,x))) (a b : ℝ) (j : Fin 3) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc a b, ∀ n, ‖frequency n j‖^N *
      ‖coefficient (fun x => F (y,x)) n‖ ≤ C := by
  obtain ⟨G,hG,_,hJ⟩ := jet F hF hP j N
  obtain ⟨C,hC,h⟩ := bounded_coeff G hG.continuous a b
  exact ⟨C,hC,fun y hy n => by simpa only [hJ,norm_mul,norm_pow,norm_neg] using h y hy n⟩

end Input3SmoothPeriodicTests
