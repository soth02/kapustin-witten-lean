import SmallBendBoundary
import MinimumTarget

noncomputable section
namespace KWA3OrdinaryTracePreservation
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open MeasureTheory Set Filter
open scoped Topology

theorem tangentialRead_add (d : Data) (s : Amplitude) (A B : Field)
    (q : BoundaryPoint) (y : ℝ) :
    tangentialRead d s (fun p => A p+B p) q y =
      tangentialRead d s A q y+tangentialRead d s B q y := by
  ext i k
  simp [tangentialRead,oneFormPullback,Finset.sum_add_distrib,mul_add]

/-- A correction trace is genuinely unweighted. This finite consumer does
not derive it from the leading condition y v -> 0. -/
theorem O2_add_of_correction_trace (d : Data) (s : Amplitude) (B v : Correction)
    (hB : O2 d s B)
    (hv : ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
      TendstoUniformlyOn (fun y q => tangentialRead d s v.1 q y)
        (fun _ => 0) (𝓝[>] 0) K) :
    O2 d s (addCorrection B v) := by
  intro K hK ho
  have h := (hB K hK ho).add (hv K hK ho)
  change TendstoUniformlyOn (fun y q => tangentialRead d s B.1 q y+
    tangentialRead d s v.1 q y) (fun q => ordinaryB d s q+0) (𝓝[>] 0) K at h
  change TendstoUniformlyOn (fun y q => tangentialRead d s (fun p => B.1 p+v.1 p) q y)
    (ordinaryB d s) (𝓝[>] 0) K
  simpa only [tangentialRead_add,_root_.Pi.add_apply,add_zero] using h

/-- Loop restriction is the existing compact-image theorem. The algebraic
monodromy of the prescribed limiting connection remains separate. -/
theorem H1_of_O2_and_monodromy (d : Data) (s : Amplitude) (B : Correction)
    (hO2 : O2 d s B)
    (hmono : ∀ γ : OrdinaryLoop d, PrescribedMonodromy d s γ) :
    H1 d s B := by
  intro γ
  exact ⟨fun j hj => O2_on_loop d s B hO2 γ j hj,hmono γ⟩

/-- The approximation's actual O2 is already certified from the base scalar
import. Only the correction trace and limiting monodromy are supplied here. -/
theorem small_actual_O2_H1_of_correction_trace (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ v : Correction,
      (∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
        TendstoUniformlyOn (fun y q => tangentialRead d s v.1 q y)
          (fun _ => 0) (𝓝[>] 0) K) →
      (∀ γ : OrdinaryLoop d, PrescribedMonodromy d s γ) →
      O2 d s (addCorrection (approximation d s) v) ∧
      H1 d s (addCorrection (approximation d s) v) := by
  obtain ⟨rho,hrho,h⟩ := KWTargetSmallBendBoundary.small_bend_O2 d hd hI
  refine ⟨rho,hrho,?_⟩
  intro s hs v hv hmono
  have hO2 := O2_add_of_correction_trace d s (approximation d s) v (h s hs).2 hv
  exact ⟨hO2,H1_of_O2_and_monodromy d s _ hO2 hmono⟩

end KWA3OrdinaryTracePreservation
