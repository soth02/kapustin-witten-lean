import FermiCorePullback
import ScalarBackgroundImport
import FermiCurvatureBounds
import FermiRegularizerNorthBounds
import SmallBendGeometry

noncomputable section
namespace KWA3ApproximationKnotFrame
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWStaticKWAlgebra
open KWTargetFermiCoreGeometry KWTargetFermiCoreFields KWTargetFermiSourceTransport

theorem fermi_frame_read_rotate (d : Data) (s : Amplitude) (j : Fin 2)
    (t : ℝ) (A : Fields) (p : Point) :
    frameRead (fermiFrame d s j t) (fun _ => rotateField (alpha d s j t)⁻¹
      (slope d s j t / alpha d s j t) A) p = A := by
  have ha : alpha d s j t ≠ 0 := by unfold alpha; positivity
  have hs : (alpha d s j t)^2 = 1+(slope d s j t)^2 :=
    Real.sq_sqrt (by positivity)
  ext i k
  fin_cases i <;> simp [frameRead,fermiFrame,rotateField,Fin.sum_univ_four,
    Pi.smul_apply,KWTargetFermiCoreGeometry.slope] at *
  all_goals field_simp [ha]
  all_goals first | linear_combination -(A 0 k) * hs | linear_combination -(A 2 k) * (alpha d s j t)^2 * hs

theorem knotRead_on_core (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point)
    (hp : boundaryPoint p ∈ core d j) (hy : p 3 ≤ d.Y) :
    knotRead d s j (approximation d s) p =
      (coreConnection d s j p,(staticBackground d).2 p) := by
  have he : fermiExtension d s j p = collarMap d s p := by
    unfold fermiExtension collarMap
    rw [KWTargetFermiCoreGeometry.psi_eq_fermi d hd s j _ hp]
  have hf := KWTargetFermiCorePullback.approximation_fields d hd s hg j p hp hy
  obtain ⟨hA,hPhi⟩ := Prod.mk.inj hf
  apply Prod.ext <;> ext i k
  · simpa only [knotRead,frameRead,he,hA] using
      congrFun (congrFun (fermi_frame_read_rotate d s j (p 0) (coreConnection d s j p) p) i) k
  · simpa only [knotRead,frameRead,he,hPhi] using
      congrFun (congrFun (fermi_frame_read_rotate d s j (p 0) ((staticBackground d).2 p) p) i) k

def spinRemainder (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Fields :=
  ![(-coreCoefficient d s j p) • ((distanceProduct d p)⁻¹ • M1 d p),0,0,0]

theorem core_difference (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    coreConnection d s j p - (staticBackground d).1 p = spinRemainder d s j p := by
  ext i k
  fin_cases i <;> simp [coreConnection,KWTargetFermiResidual.fermiA,staticBackground,
    KWStaticKWReconstruction.connection,KWStaticKWDerivatives.reconstructedA,
    staticA,spinRemainder,Pi.smul_apply]

end KWA3ApproximationKnotFrame

