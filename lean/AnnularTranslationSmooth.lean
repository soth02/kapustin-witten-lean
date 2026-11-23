import ScalarHessianConsumerAnnularIntegrals
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual singular cutoff error is smooth and compactly supported: its
cutoff derivatives erase the Newton singularity on an open neighborhood. -/
noncomputable section
set_option autoImplicit false
namespace KWAnnularTranslation
open KWA3ScalarRescaleDefs KWA3ScalarFirstJetLipschitz
open KWScalarHessianConsumer Set Metric Filter
open KWNewtonKernel (newton denominator_pos_off_origin denominator_smooth)
open scoped ContDiff Topology NNReal

theorem derivative_smooth_on (f : Spatial→ℝ) (s : Set Spatial) (hs : IsOpen s)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (i : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z=>spatialDeriv f z i) s := by
  have hd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z=>fderiv ℝ f z (Pi.single i 1)) s :=
    (hf.fderiv_of_isOpen hs (m:=(∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiffOn_const
  apply hd.congr
  intro z hz
  exact spatialDeriv_eq_fderiv
    ((hf z hz).contDiffAt (hs.mem_nhds hz) |>.differentiableAt (by simp)) i

theorem newton_smooth_off_origin (epsilon : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (newton epsilon) ({0}ᶜ : Set Spatial) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact (Real.contDiffAt_rpow_const_of_ne
    (denominator_pos_off_origin epsilon z (by simpa using hz)).ne').comp z
      (denominator_smooth epsilon).contDiffAt

theorem cutoff_error_zero_inside (chi k : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (z : Spatial) (hz : z∈ball (0:Spatial) (1/16)) : cutoffError chi k z=0 := by
  have he : chi =ᶠ[𝓝 z] fun _=>1 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ho w hw
  obtain ⟨hg,hh⟩ := cutoff_derivatives_zero chi z 1 he
  simp [cutoffError,laplacian,hg,hh]

theorem actual_error_smooth (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (epsilon : ℝ) (i j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (cutoffError chi (fun z=>hessian (newton epsilon) z i j)) := by
  let U : Set Spatial := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hk : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z=>hessian (newton epsilon) z i j) U :=
    derivative_smooth_on _ U hU
      (derivative_smooth_on _ U hU (newton_smooth_off_origin epsilon) i) j
  have he : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (cutoffError chi (fun z=>hessian (newton epsilon) z i j)) U := by
    have hp (k : Fin 3) := (derivative_smooth chi hc k).contDiffOn.mul
      (derivative_smooth_on _ U hU hk k)
    have hl : ContDiff ℝ (∞ : WithTop ℕ∞) (laplacian chi) :=
      ((derivative_smooth _ (derivative_smooth chi hc 0) 0).add
        (derivative_smooth _ (derivative_smooth chi hc 1) 1)).add
        (derivative_smooth _ (derivative_smooth chi hc 2) 2)
    exact (contDiffOn_const.mul (((hp 0).add (hp 1)).add (hp 2))).add
      (hl.contDiffOn.mul hk)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (by simp : (0:Spatial)∈ball 0 (1/16:ℝ))] with w hw
    exact cutoff_error_zero_inside chi _ ho w hw
  · exact (he z hz).contDiffAt (hU.mem_nhds hz)

theorem smooth_compact_lipschitz (k : Spatial→ℝ)
    (hk : ContDiff ℝ (∞ : WithTop ℕ∞) k) (hkc : HasCompactSupport k) :
    ∃ L : ℝ≥0,LipschitzWith L k := by
  have hd := (contDiff_infty_iff_fderiv.mp hk).2
  obtain ⟨B,hB⟩ := hd.continuous.bounded_above_of_compact_support (hkc.fderiv ℝ)
  have hB0 : 0≤B := (norm_nonneg (fderiv ℝ k 0)).trans (hB 0)
  refine ⟨⟨B,hB0⟩,lipschitzWith_of_nnnorm_fderiv_le (hk.differentiable (by simp)) ?_⟩
  intro z
  exact hB z

theorem actual_error_lipschitz (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (i j : Fin 3) :
    ∃ L : ℝ≥0,LipschitzWith L
      (cutoffError chi (fun z=>hessian (newton 0) z i j)) :=
  smooth_compact_lipschitz _ (actual_error_smooth chi hc ho 0 i j)
    (cutoff_error_compact chi _ hc hcc)

end KWAnnularTranslation
