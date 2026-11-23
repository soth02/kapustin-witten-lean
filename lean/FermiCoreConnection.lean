import FermiCoreFrame
noncomputable section
namespace KWTargetFermiCoreConnection
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry
open Set Filter
open scoped Topology ContDiff

private def explicitFrame (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : Fin 3 → BoundaryPoint :=
  ![(alpha d s j t)⁻¹ • ![1,0,slope d s j t],basis 1,
    (alpha d s j t)⁻¹ • ![-slope d s j t,0,1]]

private def frameRate (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : Fin 3 → BoundaryPoint :=
  ![curvature d s j t • ![-slope d s j t,0,1],0,
    curvature d s j t • ![-1,0,-slope d s j t]]

private theorem explicit_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (t : ℝ) (b : Fin 3) :
    HasDerivAt (fun r => explicitFrame d s j r b) (frameRate d s j t b) t := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have hu : HasDerivAt (slope d s j) (slopeDerivative d s j t) t :=
    (((contDiff_infty_iff_deriv.mp hf).2.differentiable
      (WithTop.coe_le_coe.mpr le_top) t).hasDerivAt).const_mul (s j)
  have ha0 : alpha d s j t ≠ 0 := by unfold alpha; positivity
  have hs : (alpha d s j t)^2=1+(slope d s j t)^2 := Real.sq_sqrt (by positivity)
  have ha : HasDerivAt (alpha d s j)
      (slope d s j t*slopeDerivative d s j t/alpha d s j t) t := by
    convert ((hu.pow 2).const_add 1).sqrt (by positivity : 1+(slope d s j t)^2≠0) using 1
    dsimp [alpha,KWTargetFermiCoreGeometry.slope]
    ring
  have hInv := ha.inv ha0
  have hQuot := hu.div ha ha0
  fin_cases b
  · apply hasDerivAt_pi.mpr
    intro k; fin_cases k
    · convert hInv using 1 <;> simp [explicitFrame,frameRate,Pi.smul_apply,curvature]
      field_simp [ha0]; ring
    · simpa [explicitFrame,frameRate] using hasDerivAt_const t (0:ℝ)
    · convert hQuot using 1
      · funext r; simp [explicitFrame,div_eq_mul_inv]; ring
      · simp [frameRate,curvature]
        field_simp [ha0]
        linear_combination -slopeDerivative d s j t * (alpha d s j t)^3 * hs
  · simpa [explicitFrame,frameRate] using hasDerivAt_const t (basis 1)
  · apply hasDerivAt_pi.mpr
    intro k; fin_cases k
    · convert hQuot.neg using 1
      · funext r; simp [explicitFrame,div_eq_mul_inv]; ring
      · simp [frameRate,curvature]
        field_simp [ha0]
        linear_combination -slopeDerivative d s j t * (alpha d s j t)^3 * hs
    · simpa [explicitFrame,frameRate] using hasDerivAt_const t (0:ℝ)
    · convert hInv using 1 <;> simp [explicitFrame,frameRate,Pi.smul_apply,curvature]
      field_simp [ha0]; ring


private theorem frame_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j)
    (b i : Fin 3) :
    fderiv ℝ (fun z => frame d s z b) q (basis i)=
      (if i=0 then frameRate d s j (q 0) b else 0) := by
  have he : (fun z => frame d s z b) =ᶠ[𝓝 q]
      (fun z => explicitFrame d s j (z 0) b) := by
    apply (show ∀ᶠ z in 𝓝 q, z∈core d j from (core_open d j).mem_nhds hq).mono
    intro z hz
    dsimp only
    rw [KWTargetFermiCoreFrame.frame_eq_of_validGeometry d hd s hg j z hz]
    simp [explicitFrame,normal,KWTargetFermiCoreGeometry.slope,neg_mul]
  rw [he.fderiv_eq]
  have hp : HasFDerivAt (fun z : BoundaryPoint => z 0) (ContinuousLinearMap.proj (R:=ℝ) 0) q := hasFDerivAt_apply 0 q
  have hh := (explicit_derivative d hd s j (q 0) b).hasFDerivAt.comp q hp
  have hhe := hh.fderiv
  dsimp only [Function.comp_def] at hhe
  rw [hhe]
  by_cases hi : i=0
  · subst i; simp [basis,ContinuousLinearMap.comp_apply]
  · simp [basis,ContinuousLinearMap.comp_apply,hi,Ne.symm hi]

theorem omega_on_core (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j)
    (a b i : Fin 3) :
    omega d s q a b i =
      if i=0 then
        (if a=0 ∧ b=2 then -alpha d s j (q 0)*curvature d s j (q 0)
         else if a=2 ∧ b=0 then alpha d s j (q 0)*curvature d s j (q 0) else 0)
      else 0 := by
  unfold omega
  rw [frame_derivative d hd s hg j q hq b i,
    KWTargetFermiCoreFrame.frame_eq_of_validGeometry d hd s hg j q hq]
  have hn : alpha d s j (q 0)≠0 := by unfold alpha; positivity
  have hs : (alpha d s j (q 0))^2=1+(s j*deriv (d.profile j) (q 0))^2 :=
    Real.sq_sqrt (by positivity)
  by_cases hi : i=0
  · subst i
    fin_cases a <;> fin_cases b <;>
      simp [frameRate,dot,Fin.sum_univ_three,normal,basis,Pi.single_apply,
        Matrix.vecHead,Matrix.vecTail,KWTargetFermiCoreGeometry.slope]
    · ring
    · field_simp [hn]
      linear_combination (norm := ring_nf) curvature d s j (q 0)*alpha d s j (q 0)*hs
    · field_simp [hn]
      linear_combination -curvature d s j (q 0)*hs
    · ring
  · simp [hi,dot]

end KWTargetFermiCoreConnection
