import A3InitialHolderData
import A3HeightHolder
import A3RescaledHolderNear
import A3ApproximationSmooth

noncomputable section
namespace KWA3InitialHolderAssembly
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWAlignedAugmentedSource KWA2QuadraticAlgebra KWA3ApproximationSmooth
open KWA3HolderSpace KWA3HeightHolder KWA3InitialHolderData KWA3HolderCompactBounds
open KWA3BoundaryDecayControl KWA3LinearHolder KWA3RescaledHolderNear
open KWA3HeightForcingLp KWA3HeightSourceRescale KWA3EuclideanCoordinates Set

theorem value_of_rescaled_bound (v : Correction) (p : Point) (hp : 0<p 3)
    (nu A : ℝ)
    (hv : ∀z∈normalizedBall,‖p 3 • correctionValue v (p+(p 3) • z)‖≤A*(p 3)^nu) :
    ‖correctionValue v p‖≤A*(p 3)^(nu-1) := by
  have hz : (0 : Point)∈normalizedBall := by simp [normalizedBall,euclideanBall]
  have h := hv 0 hz
  simp only [smul_zero,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h
  have he : p 3*(p 3)^(nu-1)=(p 3)^nu := by
    calc
      _ = (p 3)^(1 : ℝ)*(p 3)^(nu-1) := by rw [Real.rpow_one]
      _ = (p 3)^(1+(nu-1)) := (Real.rpow_add hp _ _).symm
      _ = _ := by congr 1; ring
  apply (mul_le_mul_left hp).mp
  calc
    _ ≤ A*(p 3)^nu := h
    _ = _ := by rw [←he]; ring

/-- Initial080 weighted Holder membership of the SAME actual correction.
The only new analytic premise is the explicit fixed linear interior estimate.
The C0 hypothesis is exactly076 CompactHeightControl; neither an initial
Holder modulus nor an improved boundary weight is assumed. -/
theorem small_actual_initial_holder (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hb1 : 1<beta) (hb2 : beta<2) (nu : ℝ) (hnu : 0≤nu) (hnu1 : nu≤1)
    (hlinear : ClassicalLinearHolder) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀v : Correction,SmoothCorrection v → CompactHeightControl v nu →
      (∀p∈halfSpace,augmentedSource (approximation d s) v p=0) →
      ∀K : Set BoundaryPoint,IsCompact K →
        ∃eta : ℝ,0<eta ∧ eta≤1 ∧
          WeightedHolderOn (heightWindow K eta) (nu-1) (1/3) (correctionValue v) := by
  obtain ⟨rd,hrd,hdata⟩ := small_actual_initial_ball_data d hd beta hI hb1 hb2
  obtain ⟨rb,hrb,hback⟩ := small_approximation_smooth d hd hI.base.smooth
  obtain ⟨L,hL,hnear⟩ := raw_near_pair hlinear
  refine ⟨min rd rb,lt_min hrd hrb,?_⟩
  intro s hs v hv hC0 hsolve K hK
  obtain ⟨A,M,F,eta,hA,hM,hF,heta,heta1,hballs⟩ :=
    hdata s (hs.trans_le (min_le_left _ _)) nu hnu hnu1 v hC0 K hK
  have hB := hback s (hs.trans_le (min_le_right _ _))
  let D := L*(A+F+M*A+‖bilinear‖*A^2)
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨eta,heta,heta1,?_⟩
  apply weightedHolder_of_raw (heightWindow_height K eta heta1)
    (nu-1) (1/3) A D (by norm_num) (by norm_num) hA hD
  · intro p hp
    exact value_of_rescaled_bound v p hp.2.1 nu A (hballs p hp).1
  · intro p hp q _ hpq
    obtain ⟨hval,hcoef,hforce⟩ := hballs p hp
    exact hnear (approximation d s) v hB hv p hp.2.1 (hp.2.2.le.trans heta1)
      nu A M F hnu hA hM hF
      (fun z hz => hsolve _ (rescaled_height_bounds p z hp.2.1 hz).1)
      hval hcoef hforce q hpq

end KWA3InitialHolderAssembly
