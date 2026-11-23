import OrdinaryFrameFields
import OrdinaryLeadingCancellation

/-! Actual derivatives of the four-dimensional frame matrix. The connection
coefficients are the actual chart connection evaluated in inverse-derived
orthonormal directions. Normal slots are zero because this collar preserves
height and its frame is independent of height. No derivative array is supplied. -/
noncomputable section
namespace KWActualFrameDerivative
open KWTargetApproximation KWTargetPerturbation KWOrdinaryDirections KWOrdinaryFrameFields
open scoped ContDiff


def actualOmega4 (d : Data) (s : Amplitude) (p : Point)
    (a b k : Fin 4) : ℝ :=
  extendCovector (fun aa => extendCovector (fun bb => extendCovector
    (fun kk => directionalOmega d s p aa bb kk) k) b) a

private def boundaryProjection : Point →L[ℝ] BoundaryPoint :=
  ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj i.castSucc)

private theorem boundaryProjection_apply (p : Point) :
    boundaryProjection p=boundaryPoint p := by
  ext i
  fin_cases i <;> rfl

private theorem boundary_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) boundaryPoint := by
  have he : boundaryPoint=(fun p=>boundaryProjection p) := by
    funext p
    exact (boundaryProjection_apply p).symm
  rw [he]
  exact boundaryProjection.contDiff

theorem frame_matrix_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p (r b : Fin 4) => frameMatrix4 d s p r b) := by
  have hf (r b : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : Point=>frame d s (boundaryPoint p) b r) :=
    ((contDiff_apply ℝ ℝ r).comp
      (KWOrdinaryFrameConnection.frame_vector_smooth d hd s hg b)).comp boundary_smooth
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro b
  fin_cases r <;> fin_cases b
  · exact hf 0 0
  · exact hf 0 1
  · exact hf 0 2
  · exact contDiff_const
  · exact hf 1 0
  · exact hf 1 1
  · exact hf 1 2
  · exact contDiff_const
  · exact hf 2 0
  · exact hf 2 1
  · exact hf 2 2
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private theorem component_derivative {f : Point → Fin 4 → Fin 4 → ℝ}
    (p v : Point) (hf : DifferentiableAt ℝ f p) (r b : Fin 4) :
    fderiv ℝ (fun q=>f q r b) p v=(fderiv ℝ f p v) r b := by
  have hh := (hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hf.hasFDerivAt) r)) b
  exact congrArg (fun L : Point →L[ℝ] ℝ=>L v) hh.fderiv

private theorem tangent_component (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p v : Point) (r b : Fin 3) :
    (fderiv ℝ (fun p (r b : Fin 4) => frameMatrix4 d s p r b) p v) r.castSucc b.castSucc=
      (fderiv ℝ (fun q=>frame d s q b) (boundaryPoint p) (boundaryPoint v)) r := by
  have hQ := (frame_matrix_smooth d hd s hg).differentiable (by norm_num) p
  rw [←component_derivative p v hQ]
  have he : (fun q=>frameMatrix4 d s q r.castSucc b.castSucc)=
      (fun q=>frame d s (boundaryPoint q) b r) := by
    funext q
    fin_cases r <;> fin_cases b <;> rfl
  rw [he]
  have hf := ((KWOrdinaryFrameConnection.frame_vector_smooth d hd s hg b).differentiable
    (by norm_num) (boundaryProjection p)).hasFDerivAt
  have hh := hf.comp p boundaryProjection.hasFDerivAt
  have hr := (hasFDerivAt_pi'.mp hh) r
  have he' : (fun q=>(fun z=>frame d s z b) (boundaryProjection q) r)=
      (fun q=>frame d s (boundaryPoint q) b r) := by
    funext q
    rw [boundaryProjection_apply]
  dsimp only [Function.comp_def] at hr
  rw [he'] at hr
  simpa only [ContinuousLinearMap.comp_apply,boundaryProjection_apply] using
    congrArg (fun L : Point →L[ℝ] ℝ=>L v) hr.fderiv

private theorem normal_row (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p v : Point) (b : Fin 4) :
    (fderiv ℝ (fun p (r b : Fin 4) => frameMatrix4 d s p r b) p v) 3 b=0 := by
  have hQ := (frame_matrix_smooth d hd s hg).differentiable (by norm_num) p
  rw [←component_derivative p v hQ]
  fin_cases b <;> simp [frameMatrix4]

private theorem normal_column (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p v : Point) (r : Fin 4) :
    (fderiv ℝ (fun p (r b : Fin 4) => frameMatrix4 d s p r b) p v) r 3=0 := by
  have hQ := (frame_matrix_smooth d hd s hg).differentiable (by norm_num) p
  rw [←component_derivative p v hQ]
  fin_cases r <;> simp [frameMatrix4]

theorem tangent_frame_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (r b k : Fin 3) :
    (fderiv ℝ (fun p (r b : Fin 4) => frameMatrix4 d s p r b) p (direction4 d s p k)) r.castSucc b.castSucc=
      ∑ a : Fin 3, frame d s (boundaryPoint p) a r * directionalOmega d s p a b k := by
  rw [tangent_component d hd s hg]
  change (fderiv ℝ (fun q=>frame d s q b) (boundaryPoint p) (direction d s p k)) r=_
  rw [directional_frame_derivative d s hg]
  simp [Finset.sum_apply,Pi.smul_apply,mul_comm]

theorem height_frame_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    fderiv ℝ (fun p (r b : Fin 4) => frameMatrix4 d s p r b) p (coordinateVector 3)=0 := by
  have hz : boundaryPoint (coordinateVector 3)=0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint,coordinateVector,Pi.single_apply]
  ext r b
  refine Fin.lastCases ?_ (fun rr => ?_) r
  · exact normal_row d hd s hg p _ _
  · refine Fin.lastCases ?_ (fun bb => ?_) b
    · exact normal_column d hd s hg p _ _
    · simpa [hz] using tangent_component d hd s hg p (coordinateVector 3) rr bb

private theorem omega_tangent (d : Data) (s : Amplitude) (p : Point) (a b k : Fin 3) :
    actualOmega4 d s p a.castSucc b.castSucc k.castSucc=directionalOmega d s p a b k := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> rfl

private theorem omega_normal_first (d : Data) (s : Amplitude) (p : Point) (b k : Fin 4) :
    actualOmega4 d s p 3 b k=0 := rfl

private theorem omega_normal_second (d : Data) (s : Amplitude) (p : Point) (a k : Fin 4) :
    actualOmega4 d s p a 3 k=0 := by
  fin_cases a <;> rfl

private theorem omega_normal_direction (d : Data) (s : Amplitude) (p : Point) (a b : Fin 4) :
    actualOmega4 d s p a b 3=0 := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem matrix_tangent (d : Data) (s : Amplitude) (p : Point) (r b : Fin 3) :
    frameMatrix4 d s p r.castSucc b.castSucc=frame d s (boundaryPoint p) b r := by
  fin_cases r <;> fin_cases b <;> rfl

private theorem direction_tangent (d : Data) (s : Amplitude) (p : Point) (a : Fin 3) :
    frameDirection d s p a.castSucc=direction4 d s p a := by
  fin_cases a <;> rfl

/-- Actual four-dimensional frame derivative in every genuine pulled-back
orthonormal direction. The RHS contains evaluated actual connection entries,
not a supplied jet array. The eta-expanded matrix uses the same Pi-valued
FrameMap convention as the Cartesian source chain-rule module. -/
theorem fderiv_frame_actual (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (a r b : Fin 4) :
    (fderiv ℝ (fun p (i j : Fin 4)=>frameMatrix4 d s p i j) p
      (frameDirection d s p a)) r b=
        ∑ c : Fin 4, frameMatrix4 d s p r c*actualOmega4 d s p c b a := by
  refine Fin.lastCases ?_ (fun rr=>?_) r
  · change (fderiv ℝ (fun p (i j:Fin 4)=>frameMatrix4 d s p i j) p
      (frameDirection d s p a)) 3 b=
        ∑c:Fin 4,frameMatrix4 d s p 3 c*actualOmega4 d s p c b a
    rw [normal_row d hd s hg p (frameDirection d s p a) b]
    fin_cases b <;> fin_cases a <;>
      simp [Fin.sum_univ_succ,frameMatrix4,actualOmega4,extendCovector]
  · refine Fin.lastCases ?_ (fun bb=>?_) b
    · change (fderiv ℝ (fun p (i j:Fin 4)=>frameMatrix4 d s p i j) p
        (frameDirection d s p a)) rr.castSucc 3=
          ∑c:Fin 4,frameMatrix4 d s p rr.castSucc c*actualOmega4 d s p c 3 a
      rw [normal_column d hd s hg p (frameDirection d s p a) rr.castSucc]
      simp [omega_normal_second]
    · refine Fin.lastCases ?_ (fun aa=>?_) a
      · change (fderiv ℝ (fun p (i j:Fin 4)=>frameMatrix4 d s p i j) p
          (coordinateVector 3)) rr.castSucc bb.castSucc=_
        rw [height_frame_derivative d hd s hg]
        simp [omega_normal_direction]
      · rw [direction_tangent,tangent_frame_derivative d hd s hg]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hl : (Fin.last 3 : Fin 4)=3 := rfl
        simp only [hl,omega_normal_first,mul_zero,add_zero,matrix_tangent,omega_tangent]

/-- The three independent connection entries in the exact order used by
the finite ordinary-pole and source-transport algebra. -/
def actualSpin (d : Data) (s : Amplitude) (p : Point) (i : Fin 3) : KWStaticKWAlgebra.Vec :=
  ![directionalOmega d s p 2 1 i,directionalOmega d s p 0 2 i,
    directionalOmega d s p 1 0 i]

theorem actual_spin_encoding (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (a b k : Fin 4) :
    KWOrdinaryLeadingCancellation.omega (actualSpin d s p) a b k=
      actualOmega4 d s p a b k := by
  have hs (i j k : Fin 3) := directional_omega_skew d hd s hg p i j k
  have hz (i k : Fin 3) : directionalOmega d s p i i k=0 := by
    have h:=hs i i k
    linarith
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [KWOrdinaryLeadingCancellation.omega,KWOrdinaryLeadingCancellation.extendSpin,
      actualSpin,actualOmega4,extendCovector,hz]
  all_goals exact (hs _ _ _).symm

end KWActualFrameDerivative
