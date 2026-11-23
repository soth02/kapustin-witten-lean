import Input1StepAProjection
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff
namespace Input1StepAProjection

/-- Project both Cartesian covariant differentiations of a smooth upper-cone field. -/
theorem nablaCartesian_twice_P27 (psi : Space → V)
    (hsmooth : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    nablaCartesian (fun x => nablaCartesian (fun y => P27 (psi y)) x i) q j =
      P27 (nablaCartesian (fun x => nablaCartesian psi x i) q j) := by
  have hopen : IsOpen {x : Space | 0 < x 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hreg (x : Space) (hx : 0 < x 2) : ContDiffAt ℝ ∞ psi x :=
    hsmooth.contDiffAt (hopen.mem_nhds hx)
  have hnear : (fun x => nablaCartesian (fun y => P27 (psi y)) x i) =ᶠ[nhds q]
      (fun x => P27 (nablaCartesian psi x i)) := by
    filter_upwards [hopen.mem_nhds hq] with x hx
    exact nablaCartesian_P27 psi x i ((hreg x hx).differentiableAt (by simp))
  have hD : DifferentiableAt ℝ (fun x => nablaCartesian psi x i) q := by
    have hpartial : DifferentiableAt ℝ (fun x => fderiv ℝ psi x (sigma i)) q :=
      ((hreg q hq).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).clm_apply
        (differentiableAt_const (sigma i))
    have ha := (KWKerRealRadialClose719.connection_smooth_at hq i).differentiableAt (by simp)
    exact hpartial.add (Input1StepAAdProd066.diagonalAd_fderiv _ psi q (sigma i) ha
      ((hreg q hq).differentiableAt (by simp))).1
  rw [← nablaCartesian_P27 (fun x => nablaCartesian psi x i) q j hD]
  exact congrArg₂ (· + ·) (congrArg (fun L : Space →L[ℝ] V => L (sigma j)) hnear.fderiv_eq)
    (congrArg (diagonalAd (modelConnection q j)) hnear.eq_of_nhds)

/-- The two literal JOIN row equations give the full covariant equation for the projected field. -/
theorem projected_equation_of_rows (psi : Space → V)
    (hsmooth : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2}) (q : Space) (hq : 0 < q 2)
    (hrows : ∀ j : Fin 3,
      (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian psi x u) q u) ((2 : Fin 8), j) =
        -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (psi q))) ((2 : Fin 8), j) ∧
      (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian psi x u) q u) ((7 : Fin 8), j) =
        -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (psi q))) ((7 : Fin 8), j)) :
    (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian (fun y => P27 (psi y)) x u) q u) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (P27 (psi q)))) := by
  simp only [nablaCartesian_twice_P27 psi hsmooth q hq, diagonalAd_P27, ← map_sum, ← map_neg]
  ext ⟨r,j⟩
  by_cases hr : r = 2 ∨ r = 7
  · rcases hr with rfl | rfl
    · simpa only [P27_apply, true_or, if_true, PiLp.neg_apply] using (hrows j).1
    · simpa only [P27_apply, or_true, if_true, PiLp.neg_apply] using (hrows j).2
  · simp [P27_apply,hr]

end Input1StepAProjection
#print axioms Input1StepAProjection.projected_equation_of_rows
