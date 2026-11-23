import CPhysOriginalMixedDensityMajorant183
import CPhysOriginalJointCartesianJets183
import CPhysOriginalSpecifiedCartesianDerivatives183
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace JPIContinuity

theorem original_joint_values_and_jets
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1;
    let g : ℝ → P := fun t => prof v n t;
    let d : ℝ → P := fun t H => radialDeriv v n t (H : ℝ);
    ContinuousOn (fun th : ℝ × ℝ => extend (g th.1) th.2) S ∧
    ContinuousOn (fun th : ℝ × ℝ => radialDeriv v n th.1 th.2) S ∧
    ContinuousOn (fun th : ℝ × ℝ => heightDeriv (g th.1) th.2) S ∧
    ContinuousOn (fun th : ℝ × ℝ => heightDeriv (d th.1) th.2) S ∧
    ContinuousOn (fun th : ℝ × ℝ => angular n (g th.1) th.2) S ∧
    ContinuousOn (fun th : ℝ × ℝ => angular n (d th.1) th.2) S := by
  intro S g d
  let γ : ℝ × ℝ → ℝ × Cartesian := fun th => (th.1, ![s th.2, 0, th.2])
  have hγ : Continuous γ := continuous_fst.prodMk
    (CPhysOriginalJointCartesianJets183.meridian_continuous.comp continuous_snd)
  obtain ⟨hF, hE⟩ := CPhysOriginalJointCartesianJets183.original_joint_cartesian_contDiff_one v hv n
  have hvF := (hF.continuous.comp hγ).continuousOn (s := S)
  have hvE := (hE.continuous.comp hγ).continuousOn (s := S)
  have hdF := ((CPhysOriginalJointCartesianJets183.spatial_fderiv_continuous _ hF).comp hγ).continuousOn (s := S)
  have hdE := ((CPhysOriginalJointCartesianJets183.spatial_fderiv_continuous _ hE).comp hγ).continuousOn (s := S)
  have hs : Continuous (fun th : ℝ × ℝ => s th.2) := by unfold s p; fun_prop
  have hs0 (th : ℝ × ℝ) (hth : th ∈ S) : s th.2 ≠ 0 := by
    have hh : th.2 ∈ Set.Ioo (0 : ℝ) 1 := hth.2
    have hp : 0 < p th.2 := by unfold p; nlinarith [hh.1, hh.2]
    exact ne_of_gt (Real.sqrt_pos.2 hp)
  have hvel : ContinuousOn (fun th : ℝ × ℝ => (![-th.2 / s th.2, 0, 1] : Cartesian)) S := by
    apply continuousOn_pi.2
    intro i
    fin_cases i
    · simp only [Matrix.cons_val_zero]
      exact continuous_snd.continuousOn.neg.div hs.continuousOn hs0
    · simp; exact continuousOn_const
    · simp; exact continuousOn_const
  have hang : Continuous (fun th : ℝ × ℝ => (![0, s th.2, 0] : Cartesian)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hextF : ContinuousOn (fun th : ℝ × ℝ => extend (g th.1) th.2) S := by
    apply hvF.congr
    intro th hth
    exact ((CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
      v hv n th.1).2 th.2 hth.2).1
  have hextE : ContinuousOn (fun th : ℝ × ℝ => radialDeriv v n th.1 th.2) S := by
    apply hvE.congr
    intro th hth
    exact ((CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
      v hv n th.1).2 th.2 hth.2).2.1
  refine ⟨hextF, hextE, ?_, ?_, ?_, ?_⟩
  · apply (hdF.clm_apply hvel).congr
    intro th hth
    exact ((CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
      v hv n th.1).2 th.2 hth.2).2.2.1
  · apply (hdE.clm_apply hvel).congr
    intro th hth
    exact ((CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
      v hv n th.1).2 th.2 hth.2).2.2.2.1
  · apply (hdF.clm_apply hang.continuousOn).congr
    intro th hth
    exact ((CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
      v hv n th.1).2 th.2 hth.2).2.2.2.2.1
  · apply (hdE.clm_apply hang.continuousOn).congr
    intro th hth
    exact ((CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
      v hv n th.1).2 th.2 hth.2).2.2.2.2.2

end JPIContinuity
