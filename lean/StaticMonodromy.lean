import PhasePrimitive
import BoundaryConclusions

/-! Explicit static monodromy of the actual two-root ordinary connection.
The loop supplies only its C1 pieces, joins, closedness and root avoidance.
No phase lift, integral winding, or parallel-transport solution is assumed. -/
noncomputable section
namespace KWTargetStaticMonodromy
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWTargetPhasePrimitive Set MeasureTheory
open scoped Topology BigOperators

local instance : NormedAddCommGroup Mat2 := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat2 := Matrix.normedSpace

def curve (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) : ℂ :=
  ((γ.segment j t 1 : ℂ) + Complex.I * (γ.segment j t 2 : ℂ))^2 - (d.a : ℂ)^2

private theorem real_formula (d : Data) (p : Point) :
    Pr d p = p 1^2-p 2^2-d.a^2 := by
  simp [Pr, roots, KWScalarCoordinateBridge.polyRe,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor]
  ring

private theorem imag_formula (d : Data) (p : Point) :
    Pi d p = 2*p 1*p 2 := by
  simp [Pi, roots, KWScalarCoordinateBridge.polyIm,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor]
  ring

private theorem curve_components (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) :
    (curve d γ j t).re = Pr d (extendPoint (γ.segment j t) 0) ∧
    (curve d γ j t).im = Pi d (extendPoint (γ.segment j t) 0) := by
  rw [real_formula, imag_formula]
  constructor
  · simp [curve, extendPoint, pow_two]
  · simp [curve, extendPoint, pow_two]; ring

private theorem curve_regular (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count) :
    ContDiffOn ℝ 1 (curve d γ j) (Icc (0 : ℝ) 1) := by
  have hx := (contDiff_apply ℝ ℝ (1 : Fin 3)).comp_contDiffOn (γ.regular j hj)
  have hw := (contDiff_apply ℝ ℝ (2 : Fin 3)).comp_contDiffOn (γ.regular j hj)
  have hz : ContDiffOn ℝ 1
      (fun t => (γ.segment j t 1 : ℂ)+Complex.I*(γ.segment j t 2 : ℂ)) (Icc (0:ℝ) 1) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hx).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hw))
  exact (hz.pow 2).sub contDiffOn_const

private theorem curve_nonzero (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count) :
    ∀ t ∈ Icc (0 : ℝ) 1, curve d γ j t ≠ 0 := by
  intro t ht hz
  obtain ⟨hr, hi⟩ := curve_components d γ j t
  rw [hz] at hr hi
  have hb := γ.avoids j hj t ht
  simp [ordinaryBoundary, boundaryModulus, ← hr, ← hi] at hb

private theorem curve_derivative (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (curve d γ j) (Icc (0 : ℝ) 1) t =
      2*((γ.segment j t 1 : ℂ)+Complex.I*(γ.segment j t 2 : ℂ))*
        (((derivWithin (γ.segment j) (Icc (0 : ℝ) 1) t) 1 : ℂ)+
          Complex.I*((derivWithin (γ.segment j) (Icc (0 : ℝ) 1) t) 2 : ℂ)) := by
  have hd := ((γ.regular j hj).differentiableOn le_rfl t ht).hasDerivWithinAt
  have hx := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mp hd 1)
  have hw := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mp hd 2)
  have hz := hx.add (hw.const_mul Complex.I)
  have hh := (hz.mul hz).sub_const ((d.a : ℂ)^2)
  have hh' : HasDerivWithinAt (curve d γ j)
      (2*((γ.segment j t 1 : ℂ)+Complex.I*(γ.segment j t 2 : ℂ))*
        (((derivWithin (γ.segment j) (Icc (0 : ℝ) 1) t) 1 : ℂ)+
          Complex.I*((derivWithin (γ.segment j) (Icc (0 : ℝ) 1) t) 2 : ℂ))) (Icc 0 1) t := by
    unfold curve
    simpa only [curve, pow_two, Function.comp_apply, Complex.ofRealCLM_apply,
      two_mul, add_mul, mul_comm] using hh
  exact hh'.derivWithin (uniqueDiffOn_Icc_zero_one t ht)

private theorem coordinate_real_derivative (d : Data) (p : Point) (i : Fin 4) :
    KWStaticKWDerivatives.coordDeriv (Pr d) p i = ![0,2*p 1,-2*p 2,0] i := by
  have h := (KWScalarCoordinateBridge.hasCoordDeriv_polyRe (roots d) p i).deriv
  fin_cases i <;> simpa [Pr, roots, KWComplexRootPotential.slope,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, two_mul] using h

private theorem coordinate_imag_derivative (d : Data) (p : Point) (i : Fin 4) :
    KWStaticKWDerivatives.coordDeriv (Pi d) p i = ![0,2*p 2,2*p 1,0] i := by
  have h := (KWScalarCoordinateBridge.hasCoordDeriv_polyIm (roots d) p i).deriv
  fin_cases i <;> simpa [Pi, roots, KWComplexRootPotential.slope,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, two_mul] using h

/-- The phase rate is the actual Cartesian connection covector evaluated on
the actual velocity of the loop, with all three boundary slots retained. -/
theorem phase_rate (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (logDerivative (curve d γ j) t).im =
      ∑ i : Fin 3, phaseDifferential d (γ.segment j t) i *
        (derivWithin (γ.segment j) (Icc (0 : ℝ) 1) t) i := by
  rw [logDerivative, curve_derivative d γ j hj t ht]
  simp only [phaseDifferential, coordinate_real_derivative, coordinate_imag_derivative,
    real_formula, imag_formula, Fin.sum_univ_succ]
  simp [curve, extendPoint, Complex.div_im, Complex.normSq_apply, pow_two]
  ring

def cumulative (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ Finset.range j, primitive (curve d γ k) 1) + primitive (curve d γ j) t

def totalPeriod (d : Data) (γ : OrdinaryLoop d) : ℂ :=
  ∑ j ∈ Finset.range γ.count, primitive (curve d γ j) 1

private theorem curve_start (d : Data) (γ : OrdinaryLoop d) :
    ∀ j < γ.count, curve d γ j 0 = curve d γ 0 0 *
      Complex.exp (∑ k ∈ Finset.range j, primitive (curve d γ k) 1) := by
  intro j
  induction j with
  | zero => intro hj; simp
  | succ j ih =>
    intro hj
    have hprev : j < γ.count := by omega
    have hjoin : curve d γ (j+1) 0 = curve d γ j 1 := by
      simp only [curve, ← γ.joins j hj]
    rw [hjoin]
    calc
      curve d γ j 1 = curve d γ j 0 * Complex.exp (primitive (curve d γ j) 1) :=
        reconstruction _ (curve_regular d γ j hprev) (curve_nonzero d γ j hprev) (by norm_num)
      _ = curve d γ 0 0 * Complex.exp (∑ k ∈ Finset.range (j+1), primitive (curve d γ k) 1) := by
        rw [ih hprev, Finset.sum_range_succ, Complex.exp_add, mul_assoc]

private theorem curve_reconstruction (d : Data) (γ : OrdinaryLoop d)
    (j : ℕ) (hj : j < γ.count) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    curve d γ j t = curve d γ 0 0 * Complex.exp (cumulative d γ j t) := by
  calc
    curve d γ j t = curve d γ j 0 * Complex.exp (primitive (curve d γ j) t) :=
      reconstruction _ (curve_regular d γ j hj) (curve_nonzero d γ j hj) ht
    _ = curve d γ 0 0 * Complex.exp (cumulative d γ j t) := by
      rw [curve_start d γ j hj, cumulative, Complex.exp_add, mul_assoc]

private theorem cumulative_last (d : Data) (γ : OrdinaryLoop d) :
    cumulative d γ (γ.count-1) 1 = totalPeriod d γ := by
  have hc : γ.count-1+1 = γ.count := by have := γ.count_pos; omega
  simp only [cumulative, totalPeriod, ← Finset.sum_range_succ, hc]

private theorem period_integer (d : Data) (γ : OrdinaryLoop d) :
    ∃ n : ℤ, totalPeriod d γ = (n : ℂ)*(2*Real.pi*Complex.I) := by
  have hlast : γ.count-1 < γ.count := by have := γ.count_pos; omega
  have hzero : 0 < γ.count := γ.count_pos
  have he := curve_reconstruction d γ (γ.count-1) hlast 1 (by norm_num)
  have hclosed : curve d γ (γ.count-1) 1 = curve d γ 0 0 := by
    simp only [curve, γ.closed]
  rw [hclosed, cumulative_last] at he
  apply Complex.exp_eq_one_iff.mp
  apply mul_left_cancel₀ (curve_nonzero d γ 0 hzero 0 (by norm_num))
  simpa using he.symm

private theorem period_phase (d : Data) (γ : OrdinaryLoop d) :
    (totalPeriod d γ).im = loopPhaseIntegral d γ := by
  simp only [totalPeriod, loopPhaseIntegral, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < γ.count := Finset.mem_range.mp hj
  rw [primitive_eq_integral _ (t := 1) (by norm_num)]
  have hc : ContinuousOn (logDerivative (curve d γ j)) (Icc (0 : ℝ) 1) :=
    ((curve_regular d γ j hj').continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl).div
      (curve_regular d γ j hj').continuousOn (curve_nonzero d γ j hj')
  have hi : IntervalIntegrable (logDerivative (curve d γ j)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hc
  change Complex.imCLM (∫ x in (0:ℝ)..1, logDerivative (curve d γ j) x) = _
  rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at ht
  exact phase_rate d γ j hj' t ht

def phase (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) : ℝ :=
  (cumulative d γ j t).im

private def rate (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, phaseDifferential d (γ.segment j t) i *
    (derivWithin (γ.segment j) (Icc (0 : ℝ) 1) t) i

private theorem phase_regular (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count) :
    ContDiff ℝ 1 (phase d γ j) := by
  exact Complex.imCLM.contDiff.comp
    (contDiff_const.add (primitive_regular_derivative _
      (curve_regular d γ j hj) (curve_nonzero d γ j hj)).1)

private theorem phase_derivative (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (phase d γ j) (rate d γ j t) (Icc 0 1) t := by
  have hp := ((primitive_regular_derivative _ (curve_regular d γ j hj)
    (curve_nonzero d γ j hj)).2 t ht).const_add
      (∑ k ∈ Finset.range j, primitive (curve d γ k) 1)
  have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hp
  simpa only [phase, cumulative, Function.comp_apply, Complex.imCLM_apply,
    phase_rate d γ j hj t ht, rate] using hh

def spinPhase (angle : ℝ) : Mat2 :=
  !![Complex.exp (-((angle : ℂ)*Complex.I)/2), 0;
     0, Complex.exp ((angle : ℂ)*Complex.I/2)]

def lift (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) : Mat2 :=
  spinPhase (phase d γ j t)

private theorem spin_zero : spinPhase 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinPhase, Matrix.one_apply]

private theorem spin_unitary (angle : ℝ) :
    (spinPhase angle).conjTranspose * spinPhase angle = 1 ∧
      Matrix.det (spinPhase angle) = 1 := by
  have hsum : -((angle : ℂ)*Complex.I)/2 + (angle : ℂ)*Complex.I/2 = 0 := by ring
  have hconj : (starRingEnd ℂ) (Complex.exp ((angle : ℂ)*Complex.I/2)) =
      Complex.exp (-((angle : ℂ)*Complex.I)/2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
    rw [map_ofNat]
  have hconj' : (starRingEnd ℂ) (Complex.exp (-((angle : ℂ)*Complex.I)/2)) =
      Complex.exp ((angle : ℂ)*Complex.I/2) := by
    rw [← hconj, Complex.conj_conj]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinPhase, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply, hconj, hconj', ← Complex.exp_add, hsum,
        add_comm ((angle : ℂ)*Complex.I/2)]
  · simp [spinPhase, Matrix.det_fin_two, ← Complex.exp_add, hsum]

private theorem spin_regular : ContDiff ℝ 1 spinPhase := by
  have hx : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)*Complex.I) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have hz : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)*Complex.I/2) :=
    by simpa only [div_eq_mul_inv] using hx.mul (contDiff_const (c := (2:ℂ)⁻¹))
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ 1 (fun x : ℝ => Complex.exp (-((x:ℂ)*Complex.I)/2))
    simpa only [neg_div] using hz.neg.cexp
  · exact contDiff_const
  · exact contDiff_const
  · exact hz.cexp

private theorem spin_derivative (angle : ℝ) :
    HasDerivAt spinPhase (KWSU2Coordinates.matrix T * spinPhase angle) angle := by
  have hz := ((hasDerivAt_id angle).ofReal_comp.mul_const Complex.I).div_const (2 : ℂ)
  have hp := hz.cexp
  have hm := hz.neg.cexp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [spinPhase, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_apply, Fin.sum_univ_two, KWSU2Coordinates.matrix, T]
  · convert hm using 1 <;> simp [neg_div]
    ring
  · simpa using hasDerivAt_const angle (0 : ℂ)
  · simpa using hasDerivAt_const angle (0 : ℂ)
  · convert hp using 1
    simp
    ring

private theorem spin_integer (n : ℤ) : spinPhase (2*Real.pi*(n : ℝ)) =
    ((-1 : ℂ)^n) • (1 : Mat2) := by
  have hp : Complex.exp ((((2*Real.pi*(n:ℝ) : ℝ) : ℂ)*Complex.I)/2) = (-1:ℂ)^n := by
    rw [show (((2*Real.pi*(n:ℝ) : ℝ) : ℂ)*Complex.I)/2 =
        (n:ℂ)*(Real.pi*Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hm : Complex.exp (-(((2*Real.pi*(n:ℝ) : ℝ) : ℂ)*Complex.I)/2) = (-1:ℂ)^n := by
    rw [show -(((2*Real.pi*(n:ℝ) : ℝ) : ℂ)*Complex.I)/2 =
        (n:ℂ)*(-(Real.pi*Complex.I)) by push_cast; ring]
    rw [Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  push_cast at hp hm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinPhase, hp, hm, Matrix.one_apply]

private theorem loop_connection_zero (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) :
    loopConnection d 0 γ j t = (-rate d γ j t) • KWSU2Coordinates.matrix T := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [loopConnection, ordinaryB_zero, rate, Fin.sum_univ_succ,
      KWSU2Coordinates.matrix, T, Matrix.smul_apply, Complex.real_smul] <;>
    ring

private theorem parallel_lift (d : Data) (γ : OrdinaryLoop d) :
    ParallelLift d 0 γ (lift d γ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [lift, phase, cumulative, primitive] using spin_zero
  · intro j _hj
    simp [lift, phase, cumulative, Finset.sum_range_succ, primitive]
  · intro j hj
    refine ⟨(spin_regular.comp (phase_regular d γ j hj)).contDiffOn, ?_⟩
    intro t ht
    obtain ⟨hu, hd⟩ := spin_unitary (phase d γ j t)
    refine ⟨hu, hd, ?_⟩
    have hh := (spin_derivative (phase d γ j t)).scomp_hasDerivWithinAt t
      (phase_derivative d γ j hj t ht)
    unfold lift
    simpa only [Function.comp_def, loop_connection_zero, neg_smul,
      neg_neg, smul_mul_assoc] using hh

/-- Every allowed fixed piecewise-C1 loop has the prescribed central monodromy
for the actual static ordinary connection. Its integral winding and normalized
SU2 lift are constructed from the loop, rather than assumed. -/
theorem prescribed_monodromy_zero (d : Data) (γ : OrdinaryLoop d) :
    PrescribedMonodromy d 0 γ := by
  obtain ⟨n, hn⟩ := period_integer d γ
  have hphase : loopPhaseIntegral d γ = 2*Real.pi*(n:ℝ) := by
    rw [← period_phase, hn]
    simp
    ring
  refine ⟨lift d γ, parallel_lift d γ, n, hphase, ?_⟩
  have hlast : phase d γ (γ.count-1) 1 = 2*Real.pi*(n:ℝ) := by
    rw [phase, cumulative_last, period_phase, hphase]
  rw [lift, hlast, spin_integer]

end KWTargetStaticMonodromy
