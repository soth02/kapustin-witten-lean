import Input3AllPeriodPrescribedSource
import Input3AllPeriodForcingProfile

open Set Metric KWTargetPerturbation KWFmu370 KWMW268 Input3AllPeriod GmOffDiagSym159 Input3SeparatedKernel
open Input3OriginalProjectors (band)
open Input3AllPeriodRegularity (Profile)
open CubeOrthogonality1160 (phase)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRealization

theorem phase_smooth (k : ℕ) (n : Lattice) : ContDiff ℝ 1 (fun p : Point => phase (a k) n (horizontal p)) := by
  have hcast (j : Fin 3) : ContDiff ℝ 1 (fun p : Point => (p j.castSucc : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ _)
  unfold phase horizontal
  exact (contDiff_const.mul (ContDiff.sum (fun j _ => contDiff_const.mul (hcast j)))).cexp

theorem phase_lipschitz (k : ℕ) (n : Lattice) : ∃ D : ℝ, 0≤D ∧ ∀ p ∈ Q0box k, ∀ q ∈ Q0box k,
    ‖phase (a k) n (horizontal p)-phase (a k) n (horizontal q)‖ ≤ D*dist p q := by
  let R := a k+4
  let S := closedBall (0:Point) R
  have inc : Q0box k ⊆ S := by
    intro p hp
    rw [show S = closedBall (0:Point) R from rfl,mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by dsimp [R]; linarith [a_pos k])).mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change |p 3|≤R
      rw [abs_of_pos hp.2.1]; dsimp [R];linarith [hp.2.2,a_pos k]
    · change |p j.castSucc|≤R
      apply (abs_le.mpr ⟨(hp.1 j).1.le,(hp.1 j).2.le⟩).trans
      dsimp [R]; linarith
  let ph := fun p : Point => phase (a k) n (horizontal p)
  have hc := phase_smooth k n
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Point) R).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|D|,abs_nonneg _,fun p hp q hq => ?_⟩
  have hh := (convex_closedBall (0:Point) R).norm_image_sub_le_of_norm_fderiv_le
    (f:=ph) (fun p _ => hc.differentiable (by norm_num) p) hD (inc hq) (inc hp)
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _))

theorem wave_bound (k : ℕ) (n : Lattice) (w : ℝ→Vec) {C : ℝ} (hC : 0≤C) (hw : Profile C w) :
    ∃ B : ℝ, 0≤B ∧ Input3Period.RhoBound k B (realMode k n w) := by
  obtain ⟨D,hD,hL⟩ := phase_lipschitz k n
  let B := ‖realize‖*(C+4*D*C)
  have h0 : 0≤4*D*C := by positivity
  refine ⟨B,by dsimp [B];positivity,?_,?_⟩
  · intro p hp
    apply (realize.le_opNorm _).trans
    rw [norm_smul, Input3AllPeriodSeparation.phase_norm (a_pos k),one_mul]
    exact mul_le_mul_of_nonneg_left ((hw.1 _ hp.2).trans (le_add_of_nonneg_right h0)) (norm_nonneg _)
  · intro p hp q hq hd
    let r := (dist p q/p 3)^(1/3:ℝ)
    have dr : 0≤dist p q/p 3 := div_nonneg dist_nonneg hp.2.1.le
    have hr : 0≤r := Real.rpow_nonneg dr _
    have rel : dist p q/p 3 ≤ r := by
      apply Real.self_le_rpow_of_le_one dr _ (by norm_num)
      exact (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have ds : dist p q ≤ 4*r := by
      calc dist p q = dist p q / p 3 * p 3 := (div_mul_cancel₀ _ hp.2.1.ne').symm
      _ ≤ r*4 := mul_le_mul rel hp.2.2.le hp.2.1.le hr
      _ = 4*r := mul_comm _ _
    have dh : |p 3-q 3|≤dist p q := by simpa only [Real.dist_eq] using dist_le_pi_dist p q 3
    have hdw := (hw.2 _ hp.2 _ hq.2 (dh.trans hd)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hp.2.1.le) (div_le_div_of_nonneg_right dh hp.2.1.le) (by norm_num)) hC)
    let z := fun p : Point => phase (a k) n (horizontal p)
    change ‖realize (z p • w (p 3)) - realize (z q • w (q 3))‖ ≤ B*r
    rw [← map_sub]
    apply (realize.le_opNorm _).trans
    have eq : z p • w (p 3) - z q • w (q 3) = z p • (w (p 3)-w (q 3)) + (z p-z q) • w (q 3) := by module
    rw [eq]
    have hh := norm_add_le (z p • (w (p 3)-w (q 3))) ((z p-z q) • w (q 3))
    rw [norm_smul,norm_smul,show ‖z p‖=1 from Input3AllPeriodSeparation.phase_norm (a_pos k) _ _,one_mul] at hh
    have hh' : ‖z p-z q‖ ≤ D*(4*r) := (hL p hp q hq).trans (mul_le_mul_of_nonneg_left ds hD)
    have hfin := hh.trans (add_le_add hdw (mul_le_mul hh' (hw.1 _ hq.2) (norm_nonneg _) (by positivity)))
    exact (mul_le_mul_of_nonneg_left hfin (norm_nonneg realize)).trans_eq (by dsimp [B,r];ring)

end Input3AllPeriodRealization
