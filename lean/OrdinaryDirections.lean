import OrdinaryFrameConnection
import BentBoundaryPullback

/-! Actual orthonormal directions pulled back by the literal collar inverse.
All derivatives below are Frechet derivatives of the constructed maps. The
ordinary connection is converted from chart directions without supplied jets. -/
noncomputable section
namespace KWOrdinaryDirections
open KWTargetApproximation KWTargetPerturbation KWOrdinaryFrameConnection
open scoped ContDiff

def physicalFrame (d : Data) (s : Amplitude) (p : Point) (a : Fin 3) : Point :=
  extendPoint (frame d s (boundaryPoint p) a) 0

def direction4 (d : Data) (s : Amplitude) (p : Point) (a : Fin 3) : Point :=
  fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (physicalFrame d s p a)

def direction (d : Data) (s : Amplitude) (p : Point) (a : Fin 3) : BoundaryPoint :=
  boundaryPoint (direction4 d s p a)

def directionalOmega (d : Data) (s : Amplitude) (p : Point) (a b k : Fin 3) : ℝ :=
  ∑ i : Fin 3, direction d s p k i * omega d s (boundaryPoint p) a b i

private def boundaryProjection : Point →L[ℝ] BoundaryPoint :=
  ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj i.castSucc)

private theorem boundaryProjection_apply (p : Point) : boundaryProjection p=boundaryPoint p := by
  ext i
  fin_cases i <;> rfl

private theorem boundary_collar (d : Data) (s : Amplitude) (p : Point) :
    boundaryPoint (collarMap d s p)=psi d s (boundaryPoint p) := by
  ext i
  fin_cases i <;> rfl

private theorem inverse_differential_right (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    (fderiv ℝ (collarMap d s) p).comp
      (fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p))=
        ContinuousLinearMap.id ℝ Point := by
  have hv : Function.invFun (collarMap d s) (collarMap d s p)=p :=
    Function.leftInverse_invFun hg.1.injective p
  have he : (fun q=>collarMap d s (Function.invFun (collarMap d s) q))=id :=
    funext (Function.rightInverse_invFun hg.1.surjective)
  have hf := hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top)
  have hi := hg.2.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top)
  have hh := ((hf _).hasFDerivAt.comp (collarMap d s p) (hi _).hasFDerivAt).fderiv
  change fderiv ℝ (fun q=>collarMap d s (Function.invFun (collarMap d s) q))
    (collarMap d s p)=_ at hh
  rw [he,hv] at hh
  simpa using hh.symm

private theorem inverse_differential_left (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    (fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)).comp
      (fderiv ℝ (collarMap d s) p)=ContinuousLinearMap.id ℝ Point := by
  have he : (fun q=>Function.invFun (collarMap d s) (collarMap d s q))=id :=
    funext (Function.leftInverse_invFun hg.1.injective)
  have hf := hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top)
  have hi := hg.2.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top)
  have hh := ((hi _).hasFDerivAt.comp p (hf p).hasFDerivAt).fderiv
  change fderiv ℝ (fun q=>Function.invFun (collarMap d s) (collarMap d s q)) p=_ at hh
  rw [he] at hh
  simpa using hh.symm

/-- The genuine inverse derivative sends the physical frame to its reference
direction, and the actual collar derivative sends that direction back. -/
theorem direction_pushforward (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) (a : Fin 3) :
    fderiv ℝ (collarMap d s) p (direction4 d s p a)=physicalFrame d s p a :=
  congrArg (fun L : Point →L[ℝ] Point => L (physicalFrame d s p a))
    (inverse_differential_right d s hg p)

private theorem collar_height_derivative (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p v : Point) :
    fderiv ℝ (collarMap d s) p v 3=v 3 := by
  have hf := (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt
  have hh := (hasFDerivAt_pi'.mp hf) (3 : Fin 4)
  have he : (fun q=>collarMap d s q 3)=(fun q : Point=>q 3) := funext (collarMap_height d s)
  rw [he] at hh
  have h := hh.unique (hasFDerivAt_apply 3 p)
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v) h

theorem direction_height_zero (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) (a : Fin 3) : direction4 d s p a 3=0 := by
  rw [←collar_height_derivative d s hg p (direction4 d s p a),direction_pushforward d s hg]
  rfl

private theorem collar_boundary_derivative (d : Data) (hd : ValidData d)
    (s : Amplitude) (hg : ValidGeometry d s) (p v : Point) :
    boundaryPoint (fderiv ℝ (collarMap d s) p v)=
      fderiv ℝ (psi d s) (boundaryPoint p) (boundaryPoint v) := by
  have hf := (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt
  have hpsi : ContDiff ℝ (∞ : WithTop ℕ∞) (psi d s) :=
    (KWTargetBentSmoothness.joint_psi_smooth d hd).comp (contDiff_const.prodMk contDiff_id)
  have hleft := boundaryProjection.hasFDerivAt.comp p hf
  have hright := ((hpsi.differentiable (WithTop.coe_le_coe.mpr le_top)
    (boundaryProjection p)).hasFDerivAt).comp p boundaryProjection.hasFDerivAt
  have he : (fun q=>boundaryProjection (collarMap d s q))=
      (fun q=>psi d s (boundaryProjection q)) := by
    funext q
    simp only [boundaryProjection_apply,boundary_collar]
  dsimp only [Function.comp_def] at hleft hright
  rw [he] at hleft
  have hh := congrArg (fun L : Point →L[ℝ] BoundaryPoint => L v) (hleft.unique hright)
  simpa only [ContinuousLinearMap.comp_apply,boundaryProjection_apply] using hh

/-- The fourth physical direction pulls back to the actual reference height
direction, because the collar is independent of height and preserves height. -/
theorem inverse_height_direction (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (coordinateVector 3)=
      coordinateVector 3 := by
  have hz : boundaryPoint (coordinateVector 3)=0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint,coordinateVector,Pi.single_apply]
  have hb := collar_boundary_derivative d hd s hg p (coordinateVector 3)
  rw [hz,map_zero] at hb
  have hF : fderiv ℝ (collarMap d s) p (coordinateVector 3)=coordinateVector 3 := by
    ext i
    fin_cases i
    · exact congrFun hb 0
    · exact congrFun hb 1
    · exact congrFun hb 2
    · exact collar_height_derivative d s hg p _
  have h := congrArg (fun L : Point →L[ℝ] Point => L (coordinateVector 3))
    (inverse_differential_left d s hg p)
  change fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)
    (fderiv ℝ (collarMap d s) p (coordinateVector 3))=coordinateVector 3 at h
  rwa [hF] at h

private theorem linear_expansion (L : BoundaryPoint →L[ℝ] BoundaryPoint)
    (v : BoundaryPoint) : L v=∑ i : Fin 3, v i • L (basis i) := by
  have he : v=∑ i : Fin 3, v i • basis i := by
    ext k
    simp [basis,Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul]

/-- Coordinate columns really reconstruct the physical frame from this
inverse-derived direction. It is not a supplied inverse-coframe identity. -/
theorem chart_pushforward (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (a : Fin 3) :
    (∑ i : Fin 3, direction d s p a i • column d s (boundaryPoint p) i)=
      frame d s (boundaryPoint p) a := by
  have hh := collar_boundary_derivative d hd s hg p (direction4 d s p a)
  rw [direction_pushforward d s hg] at hh
  have he : boundaryPoint (physicalFrame d s p a)=frame d s (boundaryPoint p) a := by
    ext i
    fin_cases i <;> rfl
  rw [he,linear_expansion] at hh
  exact hh.symm

theorem theta_duality (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (b a : Fin 3) :
    (∑ i : Fin 3, theta d s (boundaryPoint p) b i * direction d s p a i)=
      if b=a then 1 else 0 := by
  have hh := congrArg (fun v=>dot (frame d s (boundaryPoint p) b) v)
    (chart_pushforward d hd s hg p a)
  dsimp only at hh
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 (boundaryPoint p)
  rw [frame_inner d s (boundaryPoint p) h0 h1 h2] at hh
  calc
    _=dot (frame d s (boundaryPoint p) b)
        (∑i:Fin 3,direction d s p a i • column d s (boundaryPoint p) i) := by
      simp only [theta,dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=_ := hh

theorem directional_omega_skew (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (a b k : Fin 3) :
    directionalOmega d s p a b k = -directionalOmega d s p b a k := by
  unfold directionalOmega
  simp_rw [omega_skew d hd s hg (boundaryPoint p) a b]
  simp [Finset.sum_neg_distrib]

/-- Actual derivative of the frame in the inverse-derived orthonormal
direction; the coefficients are the converted actual chart connection. -/
theorem directional_frame_derivative (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (b k : Fin 3) :
    fderiv ℝ (fun q=>frame d s q b) (boundaryPoint p) (direction d s p k)=
      ∑ a : Fin 3, directionalOmega d s p a b k • frame d s (boundaryPoint p) a := by
  rw [linear_expansion]
  simp_rw [frame_derivative_expansion d s hg (boundaryPoint p) b]
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,directionalOmega,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

end KWOrdinaryDirections
