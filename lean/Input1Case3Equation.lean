import Input1Case3First
import Input1Case3Curvature
import Input1Case3Calculus
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors
open Input1Case2Calculus Input1Case2Gauge Input1StepAProjection Input1Case3Rows
open Input1Case3First Input1Case3Curvature Input1Case3Calculus
open scoped ContDiff Topology
namespace Input1Case3Equation

theorem residual (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0)
    (q : Space) (hq : 0 < q 2) (hz : Input1Case2Quotient.horizontal q ≠ 0) :
    (∑ j : Fin 3, cov j (cov j (qfun psi)) q) =
      (4 * alpha q ^ 2 + 4 * (‖Input1Case2Quotient.phi q‖ ^ 2 : ℝ)) * qfun psi q := by
  let u := qfun psi
  let b := fun x => bm (psi x)
  let v := fun x => betam (psi x)
  have firstG : ∀ᶠ x in 𝓝 q,
      (D 2 u x + 2*alpha x*u x = -2*v x ∧ covPlus u x = (-2*Complex.I)*b x) := by
    filter_upwards [posNhds q hq,nzNhds q hz] with x hx hnx
    exact first psi x hx hnx (hs.contDiffAt (posNhds x hx)) (hXi x hx) hP
  have hpsi := hs.contDiffAt (posNhds q hq)
  have hd := hpsi.differentiableAt (by simp)
  have hu : ContDiffAt ℝ ∞ u q := smooth_at psi q hpsi hz
  have hdu := hu.differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b q := by change DifferentiableAt ℝ (fun x => bm (psi x)) q; simp_rw [← bm_eq]; exact (weight 0 1).differentiableAt.comp q hd
  have hv : DifferentiableAt ℝ v q := by change DifferentiableAt ℝ (fun x => betam (psi x)) q; simp_rw [← betam_eq]; exact (weight 6 3).differentiableAt.comp q hd
  have ha := alpha_diff q hq
  have hc (j : Fin 3) : DifferentiableAt ℝ (coeff j) q := (A_diff q hq j).const_mul _
  have hsp := horizontal hu hc
  have hper (j : Fin 3) := cov_germ j (firstG.mono fun _ h => h.2)
  simp only [cov_cmul _ _ hb] at hper
  rw [hper,hper] at hsp
  have htime := D_germ 2 (firstG.mono fun _ h => h.1)
  rw [D_add _ (dpart hu _) ((ha.const_mul 2).mul hdu),
    D_mul _ (ha.const_mul 2) hdu,D_cmul _ _ ha,D_cmul _ _ hv] at htime
  have hval := (first psi q hq hz hpsi (hXi q hq) hP).1
  change D 2 u q + 2*alpha q*u q = -2*v q at hval
  have b2 := b2_row psi q
  rw [hXi q hq,show betam 0 = 0 by rw [← betam_eq, map_zero]] at b2
  dsimp only at b2
  have db (j : Fin 3) : D j b q = bm (fderiv ℝ psi q (sigma j)) := by
    change D j (fun x => bm (psi x)) q = _
    simp_rw [← bm_eq]; exact D_clm hd j _
  have dv (j : Fin 3) : D j v q = betam (fderiv ℝ psi q (sigma j)) := by
    change D j (fun x => betam (psi x)) q = _
    simp_rw [← betam_eq]; exact D_clm hd j _
  rw [← db,← db,← dv,recover_o psi q hq hz] at b2
  have norm : (starRingEnd ℂ (Input1Case2Quotient.phi q)) * Input1Case2Quotient.phi q =
      (‖Input1Case2Quotient.phi q‖^2 : ℝ) := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  change 0 = D 2 v q - 2*alpha q*v q + Complex.I * cov 0 b q + cov 1 b q +
    2 * (starRingEnd ℂ (Input1Case2Quotient.phi q)) * (2*Input1Case2Quotient.phi q*u q) at b2
  have ac (k j : Fin 3) : D j (coeff k) q = (2*Complex.I)*D j (A k) q := D_cmul _ _ (A_diff q hq k)
  rw [ac,ac] at hsp
  have cc := curvature q hq
  have tflat (f : Space → ℂ) : cov 2 f = D 2 f := by funext x; simp [cov, coeff, A_t]
  change (∑ j : Fin 3, cov j (cov j u) q) = _
  rw [Fin.sum_univ_three,tflat,tflat]
  change _ = (4 * alpha q ^ 2 + 4 * (‖Input1Case2Quotient.phi q‖ ^ 2 : ℝ)) * u q
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]; ring)) htime - hsp + 2 * b2 -
    (2*alpha q)*hval - (2*u q)*cc + (8*u q)*norm

end Input1Case3Equation
