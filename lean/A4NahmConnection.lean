import A4NahmGauge

/-! Actual directional normalization of the prescribed ordinary connection
in SO3. No choice of a polynomial half-phase or connection identity is input. -/
noncomputable section
namespace KWA4NahmConnection
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4FrameExtraction KWA4BoundaryPhase KWA4PhaseJet KWA4PhaseGauge
open KWA4NahmRotation KWA4OrdinaryConnection KWA4OrdinaryOmega KWOrdinaryFrameConnection Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem skew_transpose_action (M : Rot) (hM : ∀ i j, M i j = -M j i) (w : Vec) :
    M.transpose.mulVec w = -bracket ((1/2 : ℝ) • axial M) w := by
  have h0 : M 0 0=0 := by linarith [hM 0 0]
  have h1 : M 1 1=0 := by linarith [hM 1 1]
  have h2 : M 2 2=0 := by linarith [hM 2 2]
  have h01 := hM 0 1
  have h02 := hM 0 2
  have h12 := hM 1 2
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.transpose_apply,axial,bracket,
      Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_two,h0,h1,h2,h01,h02,h12] <;> ring

theorem frame_inverse_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (q xi : BoundaryPoint) (w : Vec) :
    (fderiv ℝ (frameMatrix3 d s) q xi).transpose.mulVec w =
      -bracket (contractedOmega d s q xi) ((frameMatrix3 d s q).transpose.mulVec w) := by
  let Q := frameMatrix3 d s q
  let D := fderiv ℝ (frameMatrix3 d s) q xi
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 q
  have hQ : Q.transpose*Q=1 := frameMatrix3_orthogonal d s q h0 h1 h2
  have hQt : Q*Q.transpose=1 := Matrix.mul_eq_one_comm.mp hQ
  have hsk (a b : Fin 3) : (Q.transpose*D) a b = -(Q.transpose*D) b a := by
    dsimp only [Q,D]
    rw [matrix_body_entry d hd s hg,matrix_body_entry d hd s hg]
    simp_rw [omega_skew d hd s hg q a b]
    simp [Finset.sum_neg_distrib]
  have hm : D.transpose.mulVec w = (Q.transpose*D).transpose.mulVec (Q.transpose.mulVec w) := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc,hQt,mul_one]
  rw [hm,skew_transpose_action _ hsk]
  change -bracket ((1/2 : ℝ) • axial ((frameMatrix3 d s q).transpose *
    fderiv ℝ (frameMatrix3 d s) q xi)) _ = _
  rw [half_axial_eq_contractedOmega d hd s hg]

theorem transpose_action_derivative (Q : ℝ → Rot) (D : Rot) (w : Vec) (t : ℝ)
    (hQ : HasDerivAt Q D t) :
    HasDerivAt (fun x => (Q x).transpose.mulVec w) (D.transpose.mulVec w) t := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun x => ∑ k : Fin 3,Q x k i*w k) (∑ k : Fin 3,D k i*w k) t
  apply HasDerivAt.sum
  intro k _
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hQ k) i)).mul_const (w k)

private theorem coordinate_real_derivative (d : Data) (p : Point) (i : Fin 4) :
    KWStaticKWDerivatives.coordDeriv (Pr d) p i = ![0,2*p 1,-2*p 2,0] i := by
  have h := (KWScalarCoordinateBridge.hasCoordDeriv_polyRe (roots d) p i).deriv
  fin_cases i <;> simpa [Pr,roots,KWComplexRootPotential.slope,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using h

private theorem coordinate_imag_derivative (d : Data) (p : Point) (i : Fin 4) :
    KWStaticKWDerivatives.coordDeriv (Pi d) p i = ![0,2*p 2,2*p 1,0] i := by
  have h := (KWScalarCoordinateBridge.hasCoordDeriv_polyIm (roots d) p i).deriv
  fin_cases i <;> simpa [Pi,roots,KWComplexRootPotential.slope,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using h

theorem phase_curve_derivative (d : Data) (g : ℝ → BoundaryPoint) (xi : BoundaryPoint) (t : ℝ)
    (hg : HasDerivAt g xi t) (hq : g t ∈ ordinaryBoundary d) :
    HasDerivAt (fun x => phaseC d (g x))
      (-contractedPhase d (g t) xi * phaseS d (g t)) t ∧
    HasDerivAt (fun x => phaseS d (g x))
      (contractedPhase d (g t) xi * phaseC d (g t)) t := by
  let f : ℝ → ℝ := fun x => Pr d (extendPoint (g x) 0)
  let h : ℝ → ℝ := fun x => Pi d (extendPoint (g x) 0)
  let df : ℝ := 2*(g t) 1*xi 1-2*(g t) 2*xi 2
  let dh : ℝ := 2*xi 1*(g t) 2+2*(g t) 1*xi 2
  have hx := hasDerivAt_pi.mp hg 1
  have hy := hasDerivAt_pi.mp hg 2
  have hf : HasDerivAt f df t := by
    dsimp only [f]
    simp only [real_formula]
    convert ((hx.pow 2).sub (hy.pow 2)).sub_const (d.a^2) using 1
    dsimp [df]
    ring
  have hh : HasDerivAt h dh t := by
    dsimp only [h]
    simp only [imag_formula]
    convert (hx.const_mul 2).mul hy using 1
  have hn : 0 < f t^2+h t^2 := by
    change 0 < Real.sqrt (f t^2+h t^2) at hq
    exact Real.sqrt_pos.mp hq
  have he := KWA4BoundaryPhaseDerivative.normalized_pair_within f h df dh t univ
    hf.hasDerivWithinAt hh.hasDerivWithinAt hn
  have hr : contractedPhase d (g t) xi = (f t*dh-h t*df)/(f t^2+h t^2) := by
    simp [contractedPhase,phaseDifferential,coordinate_real_derivative,coordinate_imag_derivative,
      Fin.sum_univ_three,f,h,df,dh,extendPoint,Matrix.cons_val_two,div_eq_mul_inv]
    ring
  simpa only [hasDerivWithinAt_univ,phaseC,phaseS,boundaryModulus,hr,f,h] using he

theorem rotation_parallel_algebra (c s rate : ℝ) (hphase : c^2+s^2=1) (omega u : Vec) :
    rotation c s (-bracket omega u) + rate • bracket axis (rotation c s u) =
      -bracket (rotation c s omega-rate • axis) (rotation c s u) := by
  have hr := rotation_bracket c s hphase omega u
  have hn : rotation c s (-bracket omega u) = -rotation c s (bracket omega u) := by
    ext i
    fin_cases i <;> simp [rotation] <;> ring
  rw [hn,←hr]
  ext i
  fin_cases i <;> simp [bracket] <;> ring

/-- Actual directional derivative of the full adjoint gauge. The result
uses the literal ordinary chart covector contracted with the given direction;
no derivative, phase-rate or connection relation is supplied as a premise. -/
theorem nahmRotation_parallel (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s))
    (q : BoundaryPoint) (hq : q ∈ ordinaryBoundary d) (xi : BoundaryPoint) (w : Vec) :
    fderiv ℝ (fun z => (nahmRotation d s z).mulVec w) q xi =
      -bracket (∑ i : Fin 3,xi i • ordinaryB d s q i) ((nahmRotation d s q).mulVec w) := by
  let g : ℝ → BoundaryPoint := fun t => q+t • xi
  have hg0 : g 0=q := by simp [g]
  have hline : HasDerivAt g xi 0 := by
    simpa only [g,id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const xi).const_add q
  have hcg := (hQ.differentiable (by simp) (g 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hact := transpose_action_derivative (fun t => frameMatrix3 d s (g t)) _ w 0 hcg
  have hphase := phase_curve_derivative d g xi 0 hline (by simpa only [hg0] using hq)
  have hrot := KWA4PhaseCurve.rotation_hasDerivWithinAt
    (fun t => phaseC d (g t)) (fun t => phaseS d (g t))
    (fun t => (frameMatrix3 d s (g t)).transpose.mulVec w)
    (contractedPhase d (g 0) xi) _ univ 0 hphase.1.hasDerivWithinAt hphase.2.hasDerivWithinAt hact.hasDerivWithinAt
  have hrot' := hasDerivWithinAt_univ.mp hrot
  have hfun : (fun t => rotation (phaseC d (g t)) (phaseS d (g t))
      ((frameMatrix3 d s (g t)).transpose.mulVec w)) =
      (fun t => (nahmRotation d s (g t)).mulVec w) := by
    funext t
    rw [nahmRotation,←Matrix.mulVec_mulVec,phaseMatrix_action]
  rw [hfun,hg0,frame_inverse_derivative d hd s hg] at hrot'
  dsimp only at hrot'
  simp only [hg0] at hrot'
  rw [rotation_parallel_algebra _ _ _ (phase_unit d q hq)] at hrot'
  have hr : rotation (phaseC d q) (phaseS d q) ((frameMatrix3 d s q).transpose.mulVec w) =
      (nahmRotation d s q).mulVec w := by rw [nahmRotation,←Matrix.mulVec_mulVec,phaseMatrix_action]
  rw [hr] at hrot'
  have hB : rotation (phaseC d q) (phaseS d q) (contractedOmega d s q xi) -
      contractedPhase d q xi • axis = ∑ i : Fin 3, xi i • ordinaryB d s q i := by
    simpa only [phaseC,phaseS] using (contracted_ordinaryB d s q xi).symm
  rw [hB] at hrot'
  have hdiff : DifferentiableAt ℝ (fun z => (nahmRotation d s z).mulVec w) q := by
    have hp := phase_regular d
    have hm : Continuous (boundaryModulus d) := by
      unfold boundaryModulus
      simp only [real_formula,imag_formula,extendPoint]
      change Continuous (fun q : BoundaryPoint => Real.sqrt
        ((q 1^2-q 2^2-d.a^2)^2+(2*q 1*q 2)^2))
      fun_prop
    have hOpen : IsOpen (ordinaryBoundary d) := isOpen_lt continuous_const hm
    have hc := ((hp.1 q hq).differentiableWithinAt (by norm_num)).differentiableAt (hOpen.mem_nhds hq)
    have hs := ((hp.2 q hq).differentiableWithinAt (by norm_num)).differentiableAt (hOpen.mem_nhds hq)
    have hv : DifferentiableAt ℝ (fun z => (frameMatrix3 d s z).transpose.mulVec w) q := by
      apply differentiableAt_pi.mpr
      intro i
      change DifferentiableAt ℝ (fun z => ∑ k : Fin 3, frameMatrix3 d s z k i * w k) q
      apply DifferentiableAt.sum
      intro k _
      exact ((differentiableAt_pi.mp (differentiableAt_pi.mp (hQ.differentiable (by simp) q) k) i)).mul_const _
    have hf : DifferentiableAt ℝ (fun z => rotation (phaseC d z) (phaseS d z)
        ((frameMatrix3 d s z).transpose.mulVec w)) q := by
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i
      · exact differentiableAt_pi.mp hv 0
      · exact (hc.mul (differentiableAt_pi.mp hv 1)).sub (hs.mul (differentiableAt_pi.mp hv 2))
      · exact (hs.mul (differentiableAt_pi.mp hv 1)).add (hc.mul (differentiableAt_pi.mp hv 2))
    simpa only [nahmRotation,←Matrix.mulVec_mulVec,phaseMatrix_action] using hf
  have hder := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hg0.symm
  exact hder.unique hrot'

theorem small_nahmRotation_parallel (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ q ∈ ordinaryBoundary d, ∀ xi : BoundaryPoint, ∀ w : Vec,
        fderiv ℝ (fun z => (nahmRotation d s z).mulVec w) q xi =
          -bracket (∑ i : Fin 3,xi i • ordinaryB d s q i) ((nahmRotation d s q).mulVec w) := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  exact ⟨rho,hrho,fun s hs q hq xi w =>
    nahmRotation_parallel d hd s (hg s hs).1 (hg s hs).2.1 q hq xi w⟩

end KWA4NahmConnection
