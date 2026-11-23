import KerRealCauchyTransformRightInverse849
import KerRealBoundedHolomorphicCircleAgreement848
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace KerRealInhomogeneousCircleCorrection851
noncomputable def particular (q : Complex × Real → Complex) (u : Complex × Real) : Complex :=
  ∫ v : Complex, (Real.pi : Complex)⁻¹ * v⁻¹ * q (u.1-v,u.2)
noncomputable def filled (R : Real) (q F : Complex × Real → Complex)
    (u : Complex × Real) : Complex :=
  KerRealCircleFillSmooth845.circleFill R (fun v => F v - particular q v) u + particular q u

theorem complex_of_dbar_zero (f : Complex → Complex) (a : Complex)
    (hf : DifferentiableAt Real f a)
    (hz : (fderiv Real f a 1 + Complex.I * fderiv Real f a Complex.I) / 2 = 0) :
    DifferentiableAt Complex f a := by
  let L := fderiv Real f a
  have he : L 1 + Complex.I * L Complex.I = 0 := by
    exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
  have hI : L Complex.I = Complex.I * L 1 := by
    have hh := congrArg (fun z : Complex => Complex.I * z) he
    simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at hh
    linear_combination -hh
  apply (differentiableAt_iff_restrictScalars Real hf).mpr
  refine ⟨ContinuousLinearMap.toSpanSingleton Complex (L 1), ?_⟩
  ext z
  change z * L 1 = L z
  have hd : z = z.re • (1 : Complex) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  conv_rhs => rw [hd, map_add, map_smul, map_smul]
  simp only [Complex.real_smul, hI]
  conv_lhs => rw [← Complex.re_add_im z]
  ring

theorem dbar_zero_of_complex (f : Complex → Complex) (a : Complex)
    (hf : DifferentiableAt Complex f a) :
    (fderiv Real f a 1 + Complex.I * fderiv Real f a Complex.I) / 2 = 0 := by
  rw [hf.fderiv_restrictScalars Real]
  have hi := (fderiv Complex f a).map_smul Complex.I (1 : Complex)
  simp only [smul_eq_mul, mul_one] at hi
  change ((fderiv Complex f a) 1 + Complex.I * (fderiv Complex f a) Complex.I) / 2 = 0
  rw [hi]
  simp [← mul_assoc]

theorem slice_norm_bounded (P : Complex × Real → Complex) (t r : Real)
    (hP : Continuous (fun a : Complex => P (a,t))) :
    BddAbove ((norm ∘ (fun a : Complex => P (a,t))) '' Metric.closedBall 0 r) :=
  (isCompact_closedBall (0 : Complex) r).bddAbove_image hP.norm.continuousOn

theorem slice_differentiable (G : Complex × Real → Complex) (a : Complex) (t : Real)
    (hG : DifferentiableAt Real G (a,t)) :
    DifferentiableAt Real (fun w => G (w,t)) a :=
  hG.comp a (hasFDerivAt_prodMk_left a t).differentiableAt

theorem holomorphic_sub_of_dbar_eq (f g : Complex → Complex) (a : Complex)
    (hf : DifferentiableAt Real f a) (hg : DifferentiableAt Real g a)
    (he : (fderiv Real f a 1 + Complex.I * fderiv Real f a Complex.I) / 2 =
      (fderiv Real g a 1 + Complex.I * fderiv Real g a Complex.I) / 2) :
    DifferentiableAt Complex (fun z => f z - g z) a := by
  apply complex_of_dbar_zero _ a (hf.sub hg)
  rw [fderiv_sub hf hg]
  simp only [ContinuousLinearMap.sub_apply]
  linear_combination he

theorem dbar_add_of_complex (f g : Complex → Complex) (a : Complex)
    (hf : DifferentiableAt Complex f a) (hg : DifferentiableAt Real g a) :
    (fderiv Real (fun w => f w + g w) a 1 +
      Complex.I * fderiv Real (fun w => f w + g w) a Complex.I) / 2 =
    (fderiv Real g a 1 + Complex.I * fderiv Real g a Complex.I) / 2 := by
  have he := dbar_zero_of_complex f a hf
  rw [fderiv_add (hf.restrictScalars Real) hg]
  simp only [ContinuousLinearMap.add_apply]
  linear_combination he

theorem bounded_sub_slice (F P : Complex × Real → Complex) (t r : Real)
    (hF : BddAbove ((norm ∘ (fun a : Complex => F (a,t))) '' (Metric.ball 0 r \ {0})))
    (hP : Continuous (fun a : Complex => P (a,t))) :
    BddAbove ((norm ∘ (fun a : Complex => F (a,t) - P (a,t))) ''
      (Metric.ball 0 r \ {0})) := by
  obtain ⟨b,hb⟩ := hF
  obtain ⟨c,hc⟩ := slice_norm_bounded P t r hP
  refine ⟨b+c, ?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hb (mem_image_of_mem _ ha))
    (hc (mem_image_of_mem _ (Metric.ball_subset_closedBall ha.1))))

set_option maxHeartbeats 800000 in
theorem filled_smooth_agrees_and_dbar
    (R : Real) (hR : 0 < R) (J : Set Real) (hJ : IsOpen J)
    (q F : Complex × Real → Complex) (A : Real) (hA : 0 < A)
    (hq : ContDiffOn Real (∞ : WithTop ℕ∞) q {u : Complex × Real | u.2 ∈ J})
    (hsupp : ∀ w : Complex, ∀ t : Real, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (hF : ContDiffOn Real (∞ : WithTop ℕ∞) F
      {u : Complex × Real | u.1 ≠ 0 ∧ ‖u.1‖ < 2*R ∧ u.2 ∈ J})
    (hBound : ∀ t ∈ J, BddAbove
      ((norm ∘ (fun a : Complex => F (a,t))) '' (Metric.ball 0 (2*R) \ {0})))
    (hEq : ∀ a : Complex, ∀ t : Real, a ≠ 0 → ‖a‖ < 2*R → t ∈ J →
      (fderiv Real (fun w : Complex => F (w,t)) a 1 +
        Complex.I * fderiv Real (fun w : Complex => F (w,t)) a Complex.I) / 2 = q (a,t)) :
    ContDiffOn Real (∞ : WithTop ℕ∞) (filled R q F)
      {u : Complex × Real | ‖u.1‖ < R ∧ u.2 ∈ J} ∧
    (∀ a : Complex, ∀ t : Real, ‖a‖ < R → a ≠ 0 → t ∈ J →
      filled R q F (a,t) = F (a,t)) ∧
    (∀ a : Complex, ∀ t : Real, ‖a‖ < R → t ∈ J →
      (fderiv Real (fun w : Complex => filled R q F (w,t)) a 1 +
        Complex.I * fderiv Real (fun w : Complex => filled R q F (w,t)) a Complex.I) / 2 = q (a,t)) := by
  let P := particular q
  let H : Complex × Real → Complex := fun u => F u - P u
  have hP : ContDiffOn Real (∞ : WithTop ℕ∞) P {u : Complex × Real | u.2 ∈ J} :=
    KerRealCauchyTransformSmooth842.cauchy_transform_contDiffOn J hJ q A hA hq hsupp
  have hPd (a : Complex) (t : Real) (ht : t ∈ J) :
      DifferentiableAt Real (fun w : Complex => P (w,t)) a :=
    slice_differentiable P a t
      ((hP.contDiffAt ((hJ.preimage continuous_snd).mem_nhds ht)).differentiableAt (by simp))
  have hPeq (a : Complex) (t : Real) (ht : t ∈ J) :
      (fderiv Real (fun w : Complex => P (w,t)) a 1 +
        Complex.I * fderiv Real (fun w : Complex => P (w,t)) a Complex.I) / 2 = q (a,t) :=
    KerRealCauchyTransformRightInverse849.cauchy_transform_dbar J hJ q A hA hq hsupp a t ht
  have hS : IsOpen {u : Complex × Real | u.1 ≠ 0 ∧ ‖u.1‖ < 2*R ∧ u.2 ∈ J} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (hJ.preimage continuous_snd))
  have hFd (a : Complex) (t : Real) (ha : a ≠ 0) (hr : ‖a‖ < 2*R) (ht : t ∈ J) :
      DifferentiableAt Real (fun w : Complex => F (w,t)) a :=
    slice_differentiable F a t
      ((hF.contDiffAt (hS.mem_nhds ⟨ha,hr,ht⟩)).differentiableAt (by simp))
  have hH : ContDiffOn Real (∞ : WithTop ℕ∞) H
      {u : Complex × Real | u.1 ≠ 0 ∧ ‖u.1‖ < 2*R ∧ u.2 ∈ J} :=
    hF.sub (hP.mono (fun _ hu => hu.2.2))
  have hHol : ∀ t ∈ J, DifferentiableOn Complex (fun a => H (a,t))
      (Metric.ball 0 (2*R) \ {0}) := by
    intro t ht a ha
    have hne : a ≠ 0 := ha.2
    have hr : ‖a‖ < 2*R := by simpa only [Metric.mem_ball, dist_zero_right] using ha.1
    have hdF := hFd a t hne hr ht
    have hdP := hPd a t ht
    exact (holomorphic_sub_of_dbar_eq _ _ a hdF hdP
      ((hEq a t hne hr ht).trans (hPeq a t ht).symm)).differentiableWithinAt
  have hHB : ∀ t ∈ J, BddAbove
      ((norm ∘ (fun a : Complex => H (a,t))) '' (Metric.ball 0 (2*R) \ {0})) := by
    intro t ht
    have hPs : ContDiff Real (∞ : WithTop ℕ∞) (fun a : Complex => P (a,t)) :=
      KerRealCauchyTransformRightInverse849.slice_contDiff J P hP t ht
    exact bounded_sub_slice F P t (2*R) (hBound t ht) hPs.continuous
  obtain ⟨hAgree, hFilledHol⟩ :=
    KerRealBoundedHolomorphicCircleAgreement848.circleFill_agrees_and_holomorphic
      R hR J hJ H hH hHol hHB
  have hFillSmooth := KerRealCircleFillSmooth845.circleFill_contDiffOn R hR J hJ H hH
  refine ⟨hFillSmooth.add (hP.mono (fun _ hu => hu.2)), ?_, ?_⟩
  · intro a t ha hne ht
    change KerRealCircleFillSmooth845.circleFill R H (a,t) + P (a,t) = F (a,t)
    rw [hAgree a t ha hne ht]
    dsimp [H]
    ring
  · intro a t ha ht
    have ha' : a ∈ Metric.ball (0 : Complex) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using ha
    have hdE := (hFilledHol t ht).differentiableAt (Metric.isOpen_ball.mem_nhds ha')
    change (fderiv Real (fun w => KerRealCircleFillSmooth845.circleFill R H (w,t) + P (w,t)) a 1 +
      Complex.I * fderiv Real (fun w => KerRealCircleFillSmooth845.circleFill R H (w,t) + P (w,t)) a Complex.I) / 2 = q (a,t)
    exact (dbar_add_of_complex _ _ a hdE (hPd a t ht)).trans (hPeq a t ht)
end KerRealInhomogeneousCircleCorrection851
