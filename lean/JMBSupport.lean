import CPhysOutputTnApplication117
import CPhysOriginalJointCartesianJets183
import CPhysOriginalSpecifiedCartesianDerivatives183
import CPhysOriginalFourierSupport079
import CPhysDomainPoleJetBound122
import CPhysDomainBnDensityBound125
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace JMBSupport

theorem extend_zero : extend (0 : P) = 0 := by
  funext h
  exact CPhysOutputTnApplication117.extend_zero h

theorem output_zero (n : ℤ) (h : ℝ) : Tn n (0 : P) h = 0 :=
  CPhysOutputTnApplication117.Tn_zero n h

theorem original_common_profile_support
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    ∃ lo hi eps : ℝ, lo < hi ∧ 0 < eps ∧
      (∀ n t (H : Height), (H : ℝ) < eps →
        prof v n t H = 0 ∧ radialDeriv v n t (H : ℝ) = 0) ∧
      (∀ n t, (t < lo ∨ hi < t) →
        prof v n t = 0 ∧ (fun H : Height => radialDeriv v n t (H : ℝ)) = 0) := by
  obtain ⟨lo, hi, eps, hlt, heps, hs⟩ :=
    CPhysOriginalFourierSupport079.original_profile_common_support v hv
  refine ⟨lo, hi, eps, hlt, heps, ?_, ?_⟩
  · intro n t H hH
    refine ⟨hs n t H (Or.inr (Or.inr hH)), ?_⟩
    have hz (u : ℝ) : extend (prof v n u) (H : ℝ) = 0 := by
      simpa only [extend, dif_pos H.property] using hs n u H (Or.inr (Or.inr hH))
    funext k
    change deriv (fun u => extend (prof v n u) (H : ℝ) k) t = 0
    have hf : (fun u => extend (prof v n u) (H : ℝ) k) = fun _ : ℝ => (0 : ℂ) := by
      funext u
      exact congrFun (hz u) k
    rw [hf, deriv_const]
  · intro n t ht
    have hp : prof v n t = 0 := by
      funext H
      exact hs n t H (ht.elim Or.inl (fun h => Or.inr (Or.inl h)))
    refine ⟨hp, ?_⟩
    funext H k
    change deriv (fun u => extend (prof v n u) (H : ℝ) k) t = 0
    have he : (fun u => extend (prof v n u) (H : ℝ) k) =ᶠ[nhds t]
        (fun _ : ℝ => (0 : ℂ)) := by
      have hopen : IsOpen {u : ℝ | u < lo ∨ hi < u} := isOpen_Iio.union isOpen_Ioi
      filter_upwards [hopen.mem_nhds ht] with u hu
      have hz := hs n u H (hu.elim Or.inl (fun h => Or.inr (Or.inl h)))
      simpa only [extend, dif_pos H.property] using congrFun hz k
    rw [he.deriv_eq, deriv_const]

end JMBSupport
