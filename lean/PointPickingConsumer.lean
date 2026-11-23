import PointPickingAbsorption

/-! The finite-dimensional point-picking argument consumes a local kernel
estimate. The kernel supplier still has to prove that estimate for the
actual eight-row equation and the original L4/L6 quantities. -/
set_option autoImplicit false
noncomputable section
namespace KWPointPicking
open KWTargetPerturbation KWA3EuclideanCoordinates KWA3HeightForcingLp
open KWHolderCutoffGeometry

theorem local_kernel_to_center_bound (C : ℝ) (hC : 0≤C) :
    ∃eta B : ℝ,0<eta ∧ 0≤B ∧
      ∀M : ℝ,0≤M → ∀f : Point→ℝ,
      ContinuousOn f normalizedBall →
      (∀q∈normalizedBall,0≤f q) →
      ∀a F : ℝ,0≤a → a≤eta → 0≤F →
      (∀p∈middleClosedBall,0<clearance p →
        ∀r : ℝ,0<r → r≤clearance p/2 →
        (∀q∈euclideanBall p r,f q≤2*f p) →
        f p≤C*a/r+C*r*(M*f p+(f p)^2)+C*r^(1/3:ℝ)*F) →
      f 0≤B*(1+M)*(a+F) := by
  obtain ⟨delta,eta,D,hdelta,hdelta2,heta,hD,habsorb⟩ := adaptive_estimate_constants C hC
  refine ⟨eta,(16/3:ℝ)*D,heta,mul_nonneg (by norm_num) hD,?_⟩
  intro M hM f hf hn a F ha haeta hF hlocal
  by_cases hzero : f 0=0
  · rw [hzero]
    positivity
  have hzero_pos : 0<f 0 := lt_of_le_of_ne
    (hn 0 (middle_subset_normalized zero_mem_middle)) (Ne.symm hzero)
  obtain ⟨p,hp,hd,hdR,hfp,hzero_le,hmax,hnear⟩ :=
    exists_positive_weighted_maximum f hf hn hzero_pos
  let T := clearance p*f p
  let r := adaptiveRadius delta (clearance p) M T
  obtain ⟨hr,hrd,hrK,hrM,hinv,hr1⟩ := adaptive_radius_properties
    delta (clearance p) M (f p) T hdelta hdelta2 hd hdR hM hfp.le rfl
  have hkernel := hlocal p hp hd r hr hrd (fun q hq=>(hnear r hr hrd q hq).2.2)
  have ht := habsorb (clearance p) M (f p) T a F
    hd hdR hM hfp.le rfl ha haeta hF hkernel
  have hc : f 0≤(16/3:ℝ)*(D*(1+M)*(a+F)) := by
    change (3/16:ℝ)*f 0≤T at hzero_le
    nlinarith only [hzero_le,ht]
  calc
    f 0≤(16/3:ℝ)*(D*(1+M)*(a+F)) := hc
    _ = _ := by ring

end KWPointPicking
