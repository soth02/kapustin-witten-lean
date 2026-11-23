import FermiCoreGeometry
noncomputable section
namespace KWTargetFermiCoreFrame
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry
open scoped ContDiff

private theorem coordinate_derivative (q : BoundaryPoint) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => Function.update q i t) (basis i) (q i) := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases h : k=i
  · subst k
    simpa [basis] using hasDerivAt_id (q i)
  · simpa [Function.update_of_ne h,basis,Pi.single_eq_of_ne h] using hasDerivAt_const (q i) (q k)

private theorem column_from_slice (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) (i : Fin 3) (v : BoundaryPoint)
    (hv : HasDerivAt (fun t => fermiMap d s j (Function.update q i t)) v (q i)) :
    column d s q i=v := by
  rw [core_column d hd s j q hq i]
  have hf : DifferentiableAt ℝ (fermiMap d s j) q :=
    ((KWTargetBentSmoothness.joint_fermi_smooth d hd j).comp
      ((contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : BoundaryPoint => s)).prodMk contDiff_id)).differentiable
        (WithTop.coe_le_coe.mpr le_top) q
  have hf' : HasFDerivAt (fermiMap d s j) (fderiv ℝ (fermiMap d s j) q) (Function.update q i (q i)) := by simpa using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt (q i) (coordinate_derivative q i)
  simpa using hh.unique hv

theorem columns (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) :
    column d s q 0=(1-curvature d s j (q 0)*q 2) • ![1,0,slope d s j (q 0)] ∧
    column d s q 1=basis 1 ∧ column d s q 2=normal d s j (q 0) := by
  have hu (i : Fin 3) (t : ℝ) : Function.update q i t =
      ![if i=0 then t else q 0, if i=1 then t else q 1, if i=2 then t else q 2] := by
    funext k; fin_cases k <;> simp [Function.update_apply,eq_comm]
  constructor
  · apply column_from_slice d hd s j q hq 0
    simpa only [hu, if_true, if_false, show (0:Fin 3)≠1 by decide,
      show (0:Fin 3)≠2 by decide] using fermi_time_derivative d hd s j (q 0) (q 1) (q 2)
  constructor
  · apply column_from_slice d hd s j q hq 1
    simpa only [hu, if_true, if_false, show (1:Fin 3)≠0 by decide,
      show (1:Fin 3)≠2 by decide] using fermi_x_derivative d s j (q 0) (q 1) (q 2)
  · apply column_from_slice d hd s j q hq 2
    simpa only [hu, if_true, if_false, show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide] using fermi_w_derivative d s j (q 0) (q 1) (q 2)


private theorem algebra_frame (u a k : ℝ) (ha : 0<a) (hs : a^2=1+u^2) (hk : 0<k) :
    KWTargetApproximation.normalize (k • ![1,0,u]) = a⁻¹ • ![1,0,u] ∧
    dot (a⁻¹ • ![1,0,u]) (basis 1)=0 ∧
    dot (a⁻¹ • ![1,0,u]) (a⁻¹ • ![-u,0,1])=0 ∧
    dot (basis 1) (a⁻¹ • ![-u,0,1])=0 ∧
    KWTargetApproximation.normalize (basis 1)=basis 1 ∧
    KWTargetApproximation.normalize (a⁻¹ • ![-u,0,1])=a⁻¹ • ![-u,0,1] := by
  have han : a≠0 := ne_of_gt ha
  have hkn : k≠0 := ne_of_gt hk
  have hnorm : euclideanNorm (k • ![1,0,u])=k*a := by
    unfold euclideanNorm dot
    have he : (∑ i:Fin 3, (k • ![1,0,u]) i*(k • ![1,0,u]) i)=(k*a)^2 := by
      simp [Fin.sum_univ_three,Pi.smul_apply]
      nlinarith [sq_nonneg k]
    rw [he,Real.sqrt_sq (by positivity)]
  have hn : euclideanNorm (a⁻¹ • ![-u,0,1])=1 := by
    unfold euclideanNorm dot
    have he : (∑ i:Fin 3, (a⁻¹ • ![-u,0,1]) i*(a⁻¹ • ![-u,0,1]) i)=1 := by
      simp [Fin.sum_univ_three,Pi.smul_apply]
      field_simp
      nlinarith [hs]
    rw [he]; norm_num
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold KWTargetApproximation.normalize; rw [hnorm]
    ext i; fin_cases i
    · simp [Pi.smul_apply,mul_inv_rev,hkn]
    · simp [Pi.smul_apply]
    · simp [Pi.smul_apply,mul_inv_rev]; field_simp; ring
  · simp [dot,Fin.sum_univ_three,basis,Pi.single_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  · simp [dot,Fin.sum_univ_three,Pi.smul_apply]; ring
  · simp [dot,Fin.sum_univ_three,basis,Pi.single_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  · norm_num [KWTargetApproximation.normalize,euclideanNorm,dot,Fin.sum_univ_three,basis,Pi.single_apply,Matrix.vecHead,Matrix.vecTail]
  · unfold KWTargetApproximation.normalize; rw [hn]; simp

theorem frame_eq (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j)
    (hpositive : 0<tangentFactor d s j q) :
    frame d s q = ![(alpha d s j (q 0))⁻¹ • ![1,0,slope d s j (q 0)],
      basis 1,normal d s j (q 0)] := by
  have ha : 0<alpha d s j (q 0) := by unfold alpha; positivity
  have hs : (alpha d s j (q 0))^2=1+(slope d s j (q 0))^2 :=
    Real.sq_sqrt (by positivity)
  have hk : 0<1-curvature d s j (q 0)*q 2 :=
    (mul_pos_iff_of_pos_left ha).mp hpositive
  obtain ⟨h0,h1,h2⟩ := columns d hd s j q hq
  obtain ⟨hn,h01,h02,h12,he,hn2⟩ := algebra_frame _ _ _ ha hs hk
  have hf : firstFrame d s q = (alpha d s j (q 0))⁻¹ • ![1,0,slope d s j (q 0)] := by
    unfold firstFrame; rw [h0]; exact hn
  have hnormal : normal d s j (q 0)=(alpha d s j (q 0))⁻¹ • ![-slope d s j (q 0),0,1] := by simp [normal,KWTargetFermiCoreGeometry.slope,neg_mul]
  have hsecond : secondFrame d s q=basis 1 := by
    simp only [secondFrame,secondRemainder,h1,hf,h01,zero_smul,sub_zero,he]
  simp only [frame,hf,hsecond,thirdRemainder,h0,h1,h2,hnormal,h02,h12,zero_smul,sub_zero,hn2]


theorem core_determinant (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) :
    Matrix.det (fun i k => column d s q k i)=tangentFactor d s j q := by
  obtain ⟨h0,h1,h2⟩ := columns d hd s j q hq
  have ha : alpha d s j (q 0)≠0 := by unfold alpha; positivity
  have hs : (alpha d s j (q 0))^2=1+(slope d s j (q 0))^2 :=
    Real.sq_sqrt (by positivity)
  simp only [Matrix.det_fin_three,h0,h1,h2]
  simp [normal,basis,Pi.single_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail,
    tangentFactor,KWTargetFermiCoreGeometry.slope] at *
  field_simp
  linear_combination -(1-curvature d s j (q 0)*q 2)*hs

theorem frame_eq_of_validGeometry (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) :
    frame d s q = ![(alpha d s j (q 0))⁻¹ • ![1,0,slope d s j (q 0)],
      basis 1,normal d s j (q 0)] := by
  apply frame_eq d hd s j q hq
  rw [←core_determinant d hd s j q hq]
  exact (hg.2.2.2.2.2.2 q).1


theorem coframe_eq (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) :
    (fun a i => theta d s q a i) =
      (![![tangentFactor d s j q,0,0],![0,1,0],![0,0,1]] : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨h0,h1,h2⟩ := columns d hd s j q hq
  have hf := frame_eq_of_validGeometry d hd s hg j q hq
  have ha : alpha d s j (q 0)≠0 := by unfold alpha; positivity
  have hs : (alpha d s j (q 0))^2=1+(s j*deriv (d.profile j) (q 0))^2 :=
    Real.sq_sqrt (by positivity)
  ext a i
  fin_cases a <;> fin_cases i <;>
    simp [theta,hf,h0,h1,h2,dot,Fin.sum_univ_three,normal,basis,Pi.single_apply,
      Pi.smul_apply,Matrix.vecHead,Matrix.vecTail,KWTargetFermiCoreGeometry.slope,tangentFactor]
  · field_simp
    linear_combination -(1-curvature d s j (q 0)*q 2)*hs
  · ring
  · ring
  · field_simp
    nlinarith [hs]

end KWTargetFermiCoreFrame
