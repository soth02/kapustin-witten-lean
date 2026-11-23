import SmallBendGeometry
import FermiCoefficientRegularity
import JointInverse

/-! Joint parameter/interior regularity of the literal fixed-scalar approximation.
No PDE or Banach-space source estimate is part of this statement. -/
noncomputable section
namespace KWTargetJointApproximation
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWStaticKWReconstruction KWScalarCoordinateBridge KWJointC2Reconstruction
open Set Filter
open scoped Topology ContDiff

private theorem partial_smooth_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {s : E} {q : F}
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) (s,q)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : E × F => fderiv ℝ (f z.1) z.2) (s,q) := by
  have ht : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : (E × F) × F => f z.1.1 z.2) ((s,q),q) :=
    hf.comp ((s,q),q) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ht.fderiv contDiffAt_snd (by simp)

private theorem dot_smooth_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E → BoundaryPoint} {z : E}
    (hv : ContDiffAt ℝ (∞ : WithTop ℕ∞) v z)
    (hw : ContDiffAt ℝ (∞ : WithTop ℕ∞) w z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q => dot (v q) (w q)) z := by
  unfold dot
  apply ContDiffAt.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).contDiffAt.comp _ hv).mul
    ((contDiff_apply ℝ ℝ i).contDiffAt.comp _ hw)

private theorem normalize_smooth_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → BoundaryPoint} {z : E}
    (hv : ContDiffAt ℝ (∞ : WithTop ℕ∞) v z)
    (hn : 0 < euclideanNorm (v z)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q => normalize (v q)) z := by
  have hd : dot (v z) (v z) ≠ 0 := by
    intro hz
    simp [euclideanNorm,hz] at hn
  have hs : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q => euclideanNorm (v q)) z :=
    (dot_smooth_at hv hv).sqrt hd
  exact (hs.inv (ne_of_gt hn)).smul hv

theorem column_joint_smooth (d : Data) (hd : ValidData d) (i : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => column d z.1 z.2 i) := by
  have ht : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : (Amplitude × BoundaryPoint) × BoundaryPoint => psi d z.1.1 z.2) :=
    (KWTargetBentSmoothness.joint_psi_smooth d hd).comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  exact (ht.fderiv contDiff_snd (by simp)).clm_apply contDiff_const

theorem frame_joint_smooth_at (d : Data) (hd : ValidData d)
    (s : Amplitude) (q : BoundaryPoint) (hg : ValidGeometry d s) (i : Fin 3) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => frame d z.1 z.2 i) (s,q) := by
  have hn := (hg.2.2.2.2.2.2 q).2
  have hc (j : Fin 3) := (column_joint_smooth d hd j).contDiffAt (x := (s,q))
  have hf : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => firstFrame d z.1 z.2) (s,q) :=
    normalize_smooth_at (hc 0) hn.1
  have hr2 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => secondRemainder d z.1 z.2) (s,q) :=
    (hc 1).sub ((dot_smooth_at hf (hc 1)).smul hf)
  have hs : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => secondFrame d z.1 z.2) (s,q) :=
    normalize_smooth_at hr2 hn.2.1
  have hr3 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => thirdRemainder d z.1 z.2) (s,q) :=
    ((hc 2).sub ((dot_smooth_at hf (hc 2)).smul hf)).sub
      ((dot_smooth_at hs (hc 2)).smul hs)
  have ht := normalize_smooth_at hr3 hn.2.2
  fin_cases i
  · exact hf
  · exact hs
  · exact ht

theorem theta_joint_smooth_at (d : Data) (hd : ValidData d)
    (s : Amplitude) (q : BoundaryPoint) (hg : ValidGeometry d s) (a i : Fin 3) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => theta d z.1 z.2 a i) (s,q) :=
  dot_smooth_at (frame_joint_smooth_at d hd s q hg a)
    (column_joint_smooth d hd i).contDiffAt

theorem omega_joint_smooth_at (d : Data) (hd : ValidData d)
    (s : Amplitude) (q : BoundaryPoint) (hg : ValidGeometry d s) (a b i : Fin 3) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => omega d z.1 z.2 a b i) (s,q) := by
  have hb := frame_joint_smooth_at d hd s q hg b
  have hder : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint =>
        fderiv ℝ (fun q' => frame d z.1 q' b) z.2 (basis i)) (s,q) :=
    (partial_smooth_at (f := fun s' q' => frame d s' q' b) hb).clm_apply contDiffAt_const
  exact dot_smooth_at (frame_joint_smooth_at d hd s q hg a) hder

private theorem spatial_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (spatialPoint : Point → KWCoordinateLaplacian.Point) :=
  (contDiff_apply ℝ ℝ 1).prodMk
    ((contDiff_apply ℝ ℝ 2).prodMk (contDiff_apply ℝ ℝ 3))

private theorem scalar_smooth_at (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) d.scalar (spatialPoint p) := by
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  exact hs.contDiffAt (ho.mem_nhds hp)

theorem gradient_smooth_at (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) (i : Fin 3) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (gradient (U d) i) p := by
  have hdu : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fderiv ℝ d.scalar) (spatialPoint p) :=
    (scalar_smooth_at d hs p hp).fderiv_right (by simp)
  have hcomp : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Point => fderiv ℝ d.scalar (spatialPoint q) (direction i)) p :=
    (hdu.comp p spatial_smooth.contDiffAt).clm_apply contDiffAt_const
  apply hcomp.congr_of_eventuallyEq
  have ho : IsOpen (halfSpace : Set Point) := isOpen_lt continuous_const (continuous_apply 3)
  filter_upwards [ho.mem_nhds hp] with q hq
  exact gradient_eq_fderiv d.scalar q i
    ((scalar_smooth_at d hs q hq).differentiableAt (by norm_num))

private theorem polynomial_smooth (d : Data) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Pr d) ∧ ContDiff ℝ (∞ : WithTop ℕ∞) (Pi d) := by
  constructor
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point => Pr d q)
    simp [Pr,roots,KWScalarCoordinateBridge.polyRe,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
    exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul
      ((contDiff_apply ℝ ℝ 1).add contDiff_const)).sub
      ((contDiff_apply ℝ ℝ 2).mul (contDiff_apply ℝ ℝ 2))
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point => Pi d q)
    simp [Pi,roots,KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
    exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul (contDiff_apply ℝ ℝ 2)).add
      ((contDiff_apply ℝ ℝ 2).mul ((contDiff_apply ℝ ℝ 1).add contDiff_const))

theorem static_smooth_at (d : Data) (hs : ScalarSmooth d) (p : Point) (hp : p∈halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (correctionValue (staticBackground d)) p := by
  have hu : ContDiffAt ℝ (∞ : WithTop ℕ∞) (U d) p :=
    (scalar_smooth_at d hs p hp).comp p spatial_smooth.contDiffAt
  have he := hu.neg.exp
  have hPr := (polynomial_smooth d).1.contDiffAt (x := p)
  have hPi := (polynomial_smooth d).2.contDiffAt (x := p)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    fin_cases i <;> fin_cases k
    all_goals first
      | exact gradient_smooth_at d hs p hp _
      | exact (gradient_smooth_at d hs p hp _).neg
      | exact contDiffAt_const
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    fin_cases i <;> fin_cases k
    all_goals first
      | exact gradient_smooth_at d hs p hp _
      | exact he.mul hPr
      | exact he.mul hPi
      | exact he.neg.mul hPi
      | exact contDiffAt_const

private theorem boundary_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (boundaryPoint : Point → BoundaryPoint) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> exact contDiff_apply ℝ ℝ _

private theorem distance_smooth_at (d : Data) (p : Point) (hp : p∈halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (distanceProduct d) p := by
  have hy : 0<p 3 := hp
  have hr (j : Fin 2) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (distance d j) p := by
    have hh : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : Point => (q 1-center d j)^2+(q 2)^2+(q 3)^2) :=
      ((((contDiff_apply ℝ ℝ 1).sub contDiff_const).pow 2).add
        ((contDiff_apply ℝ ℝ 2).pow 2)).add ((contDiff_apply ℝ ℝ 3).pow 2)
    exact hh.contDiffAt.sqrt (by positivity)
  exact (hr 0).mul (hr 1)

theorem collar_joint_smooth_at (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (p : Point) (hg : ValidGeometry d s) (hp : p∈halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => correctionValue (collar d z.1) z.2) (s,p) := by
  have hb : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => (z.1,boundaryPoint z.2)) (s,p) :=
    contDiffAt_fst.prodMk (boundary_smooth.contDiffAt.comp (s,p) contDiffAt_snd)
  have ht (a : Fin 3) (i : Fin 4) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => extendCovector (theta d z.1 (boundaryPoint z.2) a) i) (s,p) := by
    fin_cases i
    · have h := (theta_joint_smooth_at d hd s (boundaryPoint p) hg a 0).comp (s,p) hb
      exact h
    · have h := (theta_joint_smooth_at d hd s (boundaryPoint p) hg a 1).comp (s,p) hb
      exact h
    · have h := (theta_joint_smooth_at d hd s (boundaryPoint p) hg a 2).comp (s,p) hb
      exact h
    · exact contDiffAt_const
  have ho (a b : Fin 3) (i : Fin 4) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => extendCovector (omega d z.1 (boundaryPoint z.2) a b) i) (s,p) := by
    fin_cases i
    · have h := (omega_joint_smooth_at d hd s (boundaryPoint p) hg a b 0).comp (s,p) hb
      exact h
    · have h := (omega_joint_smooth_at d hd s (boundaryPoint p) hg a b 1).comp (s,p) hb
      exact h
    · have h := (omega_joint_smooth_at d hd s (boundaryPoint p) hg a b 2).comp (s,p) hb
      exact h
    · exact contDiffAt_const
  have hD : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => distanceProduct d z.2) (s,p) :=
    (distance_smooth_at d p hp).comp (s,p) contDiffAt_snd
  have hDn : distanceProduct d p≠0 := by
    have hy : 0<p 3 := hp
    unfold distanceProduct distance
    positivity
  have hPr : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Pr d z.2) (s,p) :=
    (polynomial_smooth d).1.contDiffAt.comp (s,p) contDiffAt_snd
  have hPi : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Pi d z.2) (s,p) :=
    (polynomial_smooth d).2.contDiffAt.comp (s,p) contDiffAt_snd
  have hM1 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => M1 d z.2) (s,p) := by
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact contDiffAt_const
    · exact hPr
    · exact hPi
  have hM2 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => M2 d z.2) (s,p) := by
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact contDiffAt_const
    · exact hPi.neg
    · exact hPr
  have hstat : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => correctionValue (staticBackground d) z.2) (s,p) :=
    (static_smooth_at d hs p hp).comp (s,p) contDiffAt_snd
  have huy : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => gradient (U d) 2 z.2) (s,p) :=
    (gradient_smooth_at d hs p hp 2).comp (s,p) contDiffAt_snd
  have hu : ContDiffAt ℝ (∞ : WithTop ℕ∞) (U d) p :=
    (scalar_smooth_at d hs p hp).comp p spatial_smooth.contDiffAt
  have he0 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : Point => Real.exp (-U d q)) p := hu.neg.exp
  have he : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Real.exp (-U d z.2)) (s,p) := by
    have h := he0.comp (s,p) (contDiffAt_snd :
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Prod.snd : Amplitude × Point → Point) (s,p))
    exact h
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    exact ((((contDiffAt_pi.mp hstat.fst) i).add
      (((ho 1 0 i).div hD hDn).smul hM2)).add
      ((ho 2 1 i).smul contDiffAt_const)).add
      (((ho 0 2 i).div hD hDn).smul hM1)
  · apply contDiffAt_pi.mpr
    intro i
    exact (((huy.mul (ht 0 i)).smul contDiffAt_const).add
      ((he.mul (ht 1 i)).smul hM1)).add ((he.mul (ht 2 i)).smul hM2)

theorem physical_collar_joint_smooth_at (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (s : Amplitude) (p : Point)
    (hg : ValidGeometry d s) (hp : p∈halfSpace)
    (hinv : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Function.invFun (collarMap d z.1) z.2) (s,p)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => correctionValue (physicalCollar d z.1) z.2) (s,p) := by
  let q := Function.invFun (collarMap d s) p
  have hright : collarMap d s q=p := Function.rightInverse_invFun hg.1.surjective p
  have hheight : q 3=p 3 := by
    have h := congrArg (fun z : Point => z 3) hright
    exact h
  have hq : q∈halfSpace := by
    change 0<q 3
    rw [hheight]
    exact hp
  have hmap : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => (z.1,Function.invFun (collarMap d z.1) z.2)) (s,p) :=
    contDiffAt_fst.prodMk hinv
  have hcol := (collar_joint_smooth_at d hd hs s q hg hq).comp (s,p) hmap
  have hder := partial_smooth_at
    (f := fun s' => Function.invFun (collarMap d s')) hinv
  have hdij (i j : Fin 4) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point =>
        (fderiv ℝ (Function.invFun (collarMap d z.1)) z.2 (coordinateVector i)) j) (s,p) := by
    exact (contDiffAt_pi.mp (hder.clm_apply contDiffAt_const)) j
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    unfold physicalCollar correctionPullback oneFormPullback
    dsimp only
    apply ContDiffAt.sum
    intro j _
    exact (hdij i j).mul ((contDiffAt_pi.mp ((contDiffAt_pi.mp hcol.fst) j)) k)
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    unfold physicalCollar correctionPullback oneFormPullback
    dsimp only
    apply ContDiffAt.sum
    intro j _
    exact (hdij i j).mul ((contDiffAt_pi.mp ((contDiffAt_pi.mp hcol.snd) j)) k)

theorem approximation_joint_smooth_at (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (s : Amplitude) (p : Point)
    (hg : ValidGeometry d s) (hp : p∈halfSpace)
    (hinv : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Function.invFun (collarMap d z.1) z.2) (s,p)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => correctionValue (approximation d z.1) z.2) (s,p) := by
  have hc := physical_collar_joint_smooth_at d hd hs s p hg hp hinv
  have h0 := (static_smooth_at d hs p hp).comp (s,p)
    (contDiffAt_snd : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (Prod.snd : Amplitude × Point → Point) (s,p))
  have hy : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => z.2 3) (s,p) :=
    (contDiff_apply ℝ ℝ 3).contDiffAt.comp (s,p) contDiffAt_snd
  have he : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => d.interpolation (z.2 3)) (s,p) :=
    hd.2.2.2.2.2.2.2.1.contDiffAt.comp (s,p) hy
  apply ContDiffAt.prodMk
  · exact (he.smul hc.fst).add ((contDiffAt_const.sub he).smul h0.fst)
  · exact (he.smul hc.snd).add ((contDiffAt_const.sub he).smul h0.snd)

/-- One actual amplitude radius works before all parameters and all interior
points. Both the inverse-map regularity and every frame denominator are
derived from ValidData. The scalar is supplied smooth; no PDE is required. -/
theorem small_joint_approximation (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ p : Point, p∈halfSpace → ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point => correctionValue (approximation d z.1) z.2) (s,p) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨ri,hri,hi⟩ := KWTargetJointInverse.small_joint_inverse d hd
  refine ⟨min rg ri,lt_min hrg hri,?_⟩
  intro s hs' p hp
  exact approximation_joint_smooth_at d hd hs s p
    (hg s (lt_of_lt_of_le hs' (min_le_left _ _))).1 hp
    (hi s (lt_of_lt_of_le hs' (min_le_right _ _)) p)

end KWTargetJointApproximation
