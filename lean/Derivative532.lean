import Assembly532
set_option autoImplicit false
noncomputable section
namespace KWE2RhsTwo
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWE2505
open scoped ContDiff Topology
noncomputable def negExp (u : Point → ℝ) (p : Point) : ℝ := -Real.exp (-2*u p)

theorem first_derivative {u : Point → ℝ} {p : Point}
    (hQ : DifferentiableAt ℝ coefficient p) (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ (rhs u) p = negExp u p • fderiv ℝ coefficient p + multiplier u p • fderiv ℝ u p := by
  change fderiv ℝ (fun q => -coefficient q * Real.exp (-2*u q)) p = _
  rw [fderiv_mul hQ.neg ((hu.const_mul (-2)).exp), fderiv_neg,
    fderiv_exp (hu.const_mul (-2)), fderiv_const_mul hu (-2)]
  apply ContinuousLinearMap.ext
  intro v
  simp [negExp, multiplier, smul_smul]
  ring

noncomputable def unpackH (T : Point →L[ℝ] Point →L[ℝ] ℝ) : Hessian :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 Point ℝ).symm
    ((continuousMultilinearCurryFin1 ℝ Point (Point →L[ℝ] ℝ)).symm T)

theorem unpackH_apply (T : Point →L[ℝ] Point →L[ℝ] ℝ) (v : Fin 2 → Point) :
    unpackH T v = T (v 0) (v 1) := rfl

noncomputable def curriedRemainder (u : Point → ℝ) (p : Point) : Point →L[ℝ] Point →L[ℝ] ℝ :=
  negExp u p • fderiv ℝ (fderiv ℝ coefficient) p +
  (fderiv ℝ (negExp u) p).smulRight (fderiv ℝ coefficient p) +
  (fderiv ℝ (multiplier u) p).smulRight (fderiv ℝ u p)

theorem second_derivative {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : LocalCH 2 u) {p : Point} (hp : p ∈ scalarHalfSpace) :
    fderiv ℝ (fderiv ℝ (rhs u)) p - multiplier u p • fderiv ℝ (fderiv ℝ u) p =
      curriedRemainder u p := by
  have huc := localCH_contDiffOn hu
  have hQc : ContDiffOn ℝ 2 coefficient scalarHalfSpace := hQ.of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have ha : ContDiffOn ℝ 2 (negExp u) scalarHalfSpace := (contDiffOn_const.mul huc).exp.neg
  have hb : ContDiffOn ℝ 2 (multiplier u) scalarHalfSpace := (contDiffOn_const.mul hQc).mul ((contDiffOn_const.mul huc).exp)
  have hQa := hQc.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)
  have hua := huc.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)
  have haa := ha.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)
  have hba := hb.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)
  have hQf := (hQa.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have huf := (hua.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have had := haa.differentiableAt (by norm_num)
  have hbd := hba.differentiableAt (by norm_num)
  have he : fderiv ℝ (rhs u) =ᶠ[𝓝 p] (fun q => negExp u q • fderiv ℝ coefficient q + multiplier u q • fderiv ℝ u q) := by
    filter_upwards [isOpen_scalarHalfSpace.mem_nhds hp] with q hq
    exact first_derivative
      ((hQc.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hq)).differentiableAt (by norm_num))
      ((huc.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hq)).differentiableAt (by norm_num))
  rw [he.fderiv_eq, fderiv_add (had.smul hQf) (hbd.smul huf), fderiv_smul had hQf, fderiv_smul hbd huf]
  unfold curriedRemainder
  abel

theorem remainder_eq_curried {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : LocalCH 2 u) {p : Point} (hp : p ∈ scalarHalfSpace) :
    remainder u p = unpackH (curriedRemainder u p) := by
  ext v
  have h := congrArg (fun T : Point →L[ℝ] Point →L[ℝ] ℝ => T (v 0) (v 1)) (second_derivative hQ hu hp)
  simpa only [remainder, ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply,
    iteratedFDeriv_two_apply, unpackH_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply] using h


theorem curriedRemainder_c1 {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : LocalCH 2 u) : ContDiffOn ℝ 1 (curriedRemainder u) scalarHalfSpace := by
  have huc := localCH_contDiffOn hu
  have hQc : ContDiffOn ℝ 2 coefficient scalarHalfSpace := hQ.of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have ha : ContDiffOn ℝ 2 (negExp u) scalarHalfSpace := (contDiffOn_const.mul huc).exp.neg
  have hb : ContDiffOn ℝ 2 (multiplier u) scalarHalfSpace := (contDiffOn_const.mul hQc).mul ((contDiffOn_const.mul huc).exp)
  have hQd : ContDiffOn ℝ 1 (fderiv ℝ coefficient) scalarHalfSpace := by
    intro p hp
    exact ((hQc.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).fderiv_right (by norm_num)).contDiffWithinAt
  have hud : ContDiffOn ℝ 1 (fderiv ℝ u) scalarHalfSpace := by
    intro p hp
    exact ((huc.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).fderiv_right (by norm_num)).contDiffWithinAt
  have had : ContDiffOn ℝ 1 (fderiv ℝ (negExp u)) scalarHalfSpace := by
    intro p hp
    exact ((ha.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).fderiv_right (by norm_num)).contDiffWithinAt
  have hbd : ContDiffOn ℝ 1 (fderiv ℝ (multiplier u)) scalarHalfSpace := by
    intro p hp
    exact ((hb.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).fderiv_right (by norm_num)).contDiffWithinAt
  have hQdd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ coefficient)) scalarHalfSpace := by
    have h3 : ContDiffOn ℝ 3 coefficient scalarHalfSpace := hQ.of_le
      (by exact WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
    intro p hp
    exact (((h3.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)).contDiffWithinAt
  have hcur : ContDiffOn ℝ 1 (curriedRemainder u) scalarHalfSpace :=
    (((ha.of_le (by norm_num)).smul hQdd).add (had.smulRight hQd)).add (hbd.smulRight hud)
  exact hcur

theorem d2Rhs_proved : D2Rhs := by
  intro u hQ hu
  have hcur := curriedRemainder_c1 hQ hu
  let U : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Point) (Point →L[ℝ] ℝ)) →L[ℝ] Hessian :=
    (continuousMultilinearCurryRightEquiv' ℝ 1 Point ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have houter : ContDiff ℝ 1 U := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Point) (Point →L[ℝ] ℝ)) (F := Hessian) (n := 1) U
  have hfull : ContDiffOn ℝ 1 (fun p => unpackH (curriedRemainder u p)) scalarHalfSpace := by
    simpa only [unpackH, Function.comp_def, U] using houter.comp_contDiffOn
      ((continuousMultilinearCurryFin1 ℝ Point (Point →L[ℝ] ℝ)).symm.contDiff.comp_contDiffOn hcur)
  apply hfull.congr
  intro p hp
  exact remainder_eq_curried hQ hu hp

theorem rhsTwo : RhsTwo505 := rhsTwo_of_D2Rhs d2Rhs_proved
end KWE2RhsTwo
