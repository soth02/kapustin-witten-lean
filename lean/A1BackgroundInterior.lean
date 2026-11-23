import A1Geometry
import JointApproximation

/-! Uniform parameter control of the actual composed approximation on the
positive-height part of the support window. This is evaluation at the actual
alignment, not a coordinate pullback or an assumed background substitute. -/
noncomputable section
namespace KWA1BackgroundInterior
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWA1Geometry Set
open scoped ContDiff

def scaledDifference (d:Data) (s:Amplitude) (p:Point) :=
  p 3 • (correctionValue (approximation d s) (alignment d s p)-
    correctionValue (staticBackground d) p)

private theorem norm_le_amplitude (s:Amplitude) : ‖s‖≤amplitudeSize s := by
  apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
  intro i
  fin_cases i <;> simp only [Real.norm_eq_abs,amplitudeSize]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem amplitude_le_norm (s:Amplitude) : amplitudeSize s≤2*‖s‖ := by
  have h0 := norm_le_pi_norm s 0
  have h1 := norm_le_pi_norm s 1
  simp only [Real.norm_eq_abs] at h0 h1
  unfold amplitudeSize
  linarith

/-- Constants precede all amplitudes and points. The compact band includes
the full height-cutoff transition and its upper endpoint; it excludes y=0.
Only ValidData and actual scalar smoothness are used. -/
theorem positive_height_background_difference (d:Data) (hd:ValidData d)
    (hs:ScalarSmooth d) :
    ∃C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude,
      amplitudeSize s<rho → ∀p:Point, p∈supportWindow d → d.Y≤p 3 →
      ‖p 3 • (correctionValue (approximation d s) (alignment d s p)-
        correctionValue (staticBackground d) p)‖≤C*amplitudeSize s := by
  obtain ⟨ra,hra,ha⟩ := KWTargetJointApproximation.small_joint_approximation d hd hs
  let K := supportWindow d ∩ {p:Point | d.Y≤p 3}
  have hK : IsCompact K := (supportWindow_compact d hd).inter_right
    (isClosed_le continuous_const (continuous_apply 3))
  have hY : 0<d.Y := hd.2.2.2.2.1
  have hf : ∀s:Amplitude, ‖s‖<ra/2 → ∀p∈K,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry (scaledDifference d)) (s,p) := by
    intro s hsn p hp
    have hsa : amplitudeSize s<ra := (amplitude_le_norm s).trans_lt (by linarith)
    have hyp : p∈halfSpace := hY.trans_le hp.2
    have hyF : alignment d s p∈halfSpace := by
      change 0<alignment d s p 3
      rw [alignment_height]
      exact hyp
    have hcomp := (ha s hsa (alignment d s p) hyF).comp (s,p)
      (contDiffAt_fst.prodMk (joint_alignment_smooth d hd).contDiffAt)
    have hstatic := (KWTargetJointApproximation.static_smooth_at d hs p hyp).comp
      (s,p) contDiffAt_snd
    have hh : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z:Amplitude×Point => z.2 3) (s,p) :=
      ((contDiff_apply ℝ ℝ 3).comp contDiff_snd).contDiffAt
    exact hh.smul (hcomp.sub hstatic)
  obtain ⟨C,hC,r,hr,hbound⟩ := compact_parameter_package
    (scaledDifference d) K hK (ra/2) (by positivity) hf
  refine ⟨C,hC,r,hr,?_⟩
  intro s hsa p hp hy
  have hb := (hbound s ((norm_le_amplitude s).trans_lt hsa) p ⟨hp,hy⟩).2.2
  have hz : scaledDifference d 0 p=0 := by
    simp [scaledDifference,approximation_zero,alignment_zero]
  rw [hz,sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (norm_le_amplitude s) hC)

end KWA1BackgroundInterior
