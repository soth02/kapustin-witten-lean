import BoundaryConclusions
import StaticMonodromy

/-! Static ordinary connection trace. The scalar derivative convergence is an
explicit analytic premise, not a consequence of scalar existence or a PDE. -/
noncomputable section
namespace KWTargetOrdinaryTrace
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWStaticKWReconstruction KWStaticKWDerivatives Set Filter
open scoped Topology

abbrev DerivativePair := Fin 2 → ℝ
abbrev TangentialField := Fin 3 → KWSU2Coordinates.Vec

def scalarTangential (d : Data) (q : BoundaryPoint) (y : ℝ) : DerivativePair :=
  ![gradient (U d) 0 (extendPoint q y),gradient (U d) 1 (extendPoint q y)]

/-- Rational gradient of log|z²-a²|, ordered (x,w). -/
def referenceTangential (d : Data) (q : BoundaryPoint) : DerivativePair :=
  let r := q 1^2-q 2^2-d.a^2
  let b := 2*q 1*q 2
  ![(r*(2*q 1)+b*(2*q 2))/(r^2+b^2),
    (r*(-2*q 2)+b*(2*q 1))/(r^2+b^2)]

def embed (v : DerivativePair) : TangentialField := ![0,![v 1,0,0],![-v 0,0,0]]
def recover (a : TangentialField) : DerivativePair := ![-a 2 0,a 1 0]

def ScalarTangentialTrace (d : Data) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    TendstoUniformlyOn (fun y q => scalarTangential d q y)
      (referenceTangential d) (𝓝[>] 0) K

private theorem real_formula (d : Data) (p : KWTargetPerturbation.Point) : Pr d p = p 1^2-p 2^2-d.a^2 := by
  simp [Pr,roots,KWScalarCoordinateBridge.polyRe,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
  ring
private theorem imag_formula (d : Data) (p : KWTargetPerturbation.Point) : Pi d p = 2*p 1*p 2 := by
  simp [Pi,roots,KWScalarCoordinateBridge.polyIm,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
  ring
private theorem real_derivative (d : Data) (p : KWTargetPerturbation.Point) (i : Fin 4) :
    coordDeriv (Pr d) p i = ![0,2*p 1,-2*p 2,0] i := by
  have h := (KWScalarCoordinateBridge.hasCoordDeriv_polyRe (roots d) p i).deriv
  fin_cases i <;> simpa [Pr,roots,KWComplexRootPotential.slope,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using h
private theorem imag_derivative (d : Data) (p : KWTargetPerturbation.Point) (i : Fin 4) :
    coordDeriv (Pi d) p i = ![0,2*p 2,2*p 1,0] i := by
  have h := (KWScalarCoordinateBridge.hasCoordDeriv_polyIm (roots d) p i).deriv
  fin_cases i <;> simpa [Pi,roots,KWComplexRootPotential.slope,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using h

theorem reference_connection (d : Data) (q : BoundaryPoint) :
    ordinaryB d 0 q = embed (referenceTangential d q) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [ordinaryB_zero,embed,referenceTangential,phaseDifferential,
      real_derivative,imag_derivative,real_formula,imag_formula,extendPoint,T]
  all_goals ring

theorem static_connection (d : Data) (q : BoundaryPoint) (y : ℝ) :
    tangentialRead d 0 (staticBackground d).1 q y = embed (scalarTangential d q y) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [tangentialRead,collarMap_zero,oneFormPullback_id,staticBackground,
      connection,reconstructedA,KWStaticKWAlgebra.staticA,embed,scalarTangential]

private theorem recover_embed (v : DerivativePair) : recover (embed v) = v := by
  ext i
  fin_cases i <;> simp [recover,embed]
private theorem embed_uniform : UniformContinuous embed := by
  apply uniformContinuous_pi.mpr
  intro i
  apply uniformContinuous_pi.mpr
  intro k
  fin_cases i <;> fin_cases k <;>
    simp only [embed,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    first | exact uniformContinuous_const | exact Pi.uniformContinuous_proj (fun _ : Fin 2 => ℝ) 1 |
      exact (Pi.uniformContinuous_proj (fun _ : Fin 2 => ℝ) 0).neg
private theorem recover_uniform : UniformContinuous recover := by
  apply uniformContinuous_pi.mpr
  intro i
  fin_cases i
  · exact ((Pi.uniformContinuous_proj (fun _ : Fin 3 => ℝ) 0).comp
      (Pi.uniformContinuous_proj (fun _ : Fin 3 => KWSU2Coordinates.Vec) 2)).neg
  · exact (Pi.uniformContinuous_proj (fun _ : Fin 3 => ℝ) 0).comp
      (Pi.uniformContinuous_proj (fun _ : Fin 3 => KWSU2Coordinates.Vec) 1)

theorem trace_iff_O2 (d : Data) : ScalarTangentialTrace d ↔ O2 d 0 (staticBackground d) := by
  constructor
  · intro hs K hK hOrd
    have h := embed_uniform.comp_tendstoUniformlyOn (hs K hK hOrd)
    simpa only [Function.comp_def,← static_connection,← reference_connection] using h
  · intro hs K hK hOrd
    have h := recover_uniform.comp_tendstoUniformlyOn (hs K hK hOrd)
    simpa only [Function.comp_def,static_connection,reference_connection,recover_embed] using h

private theorem reference_continuous (d : Data) :
    ContinuousOn (referenceTangential d) (ordinaryBoundary d) := by
  apply continuousOn_pi.mpr
  intro i
  have hn : ∀ q∈ordinaryBoundary d,
      (q 1^2-q 2^2-d.a^2)^2+(2*q 1*q 2)^2 ≠ 0 := by
    intro q hq
    change 0<Real.sqrt _ at hq
    rw [Real.sqrt_pos,real_formula,imag_formula] at hq
    exact ne_of_gt hq
  fin_cases i <;>
    apply ContinuousOn.div <;> first | fun_prop | exact hn

def pad (a : TangentialField) : KWStaticKWAlgebra.Fields := ![a 0,a 1,a 2,0]
private theorem pad_uniform : UniformContinuous pad := by
  apply uniformContinuous_pi.mpr
  intro i
  fin_cases i
  · exact Pi.uniformContinuous_proj _ 0
  · exact Pi.uniformContinuous_proj _ 1
  · exact Pi.uniformContinuous_proj _ 2
  · exact uniformContinuous_const

private theorem full_static_connection (d : Data) (q : BoundaryPoint) (y : ℝ) :
    ordinaryRead d 0 (staticBackground d).1 q y = pad (embed (scalarTangential d q y)) := by
  rw [ordinaryRead_zero]
  rfl

private theorem weighted_uniform_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set BoundaryPoint} {F : ℝ → BoundaryPoint → E} {f : BoundaryPoint → E}
    (h : TendstoUniformlyOn F f (𝓝[>] (0:ℝ)) K)
    (hb : ∃ C, ∀ q∈K, ‖f q‖≤C) :
    TendstoUniformlyOn (fun y q => y • F y q) (fun _ => 0) (𝓝[>] (0:ℝ)) K := by
  obtain ⟨C,hC⟩ := hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hm : 0 < |C|+1 := by positivity
  have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, |y| < ε/(|C|+1) :=
    ((continuous_abs.tendsto 0).eventually
      (eventually_lt_nhds (show |(0:ℝ)|<ε/(|C|+1) by simpa using div_pos hε hm))).filter_mono nhdsWithin_le_nhds
  have hf := Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one
  filter_upwards [hy,hf] with y hy hf q hq
  have hnorm : ‖F y q‖ < |C|+1 := by
    have hd := hf q hq
    rw [dist_eq_norm] at hd
    have hh' := norm_add_le (F y q-f q) (f q)
    have he : F y q-f q+f q=F y q := sub_add_cancel _ _
    rw [he,norm_sub_rev] at hh'
    have := hC q hq
    have := le_abs_self C
    linarith
  rw [dist_zero_left,norm_smul,Real.norm_eq_abs]
  calc
    |y| * ‖F y q‖ ≤ |y| * (|C|+1) := mul_le_mul_of_nonneg_left hnorm.le (abs_nonneg y)
    _ < ε := (lt_div_iff₀ hm).mp hy

theorem O2_implies_weighted_connection (d : Data) (hs : O2 d 0 (staticBackground d)) :
    ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
      TendstoUniformlyOn (fun y q => y • ordinaryRead d 0 (staticBackground d).1 q y)
        (fun _ => 0) (𝓝[>] 0) K := by
  intro K hK hOrd
  have htrace := (trace_iff_O2 d).mpr hs K hK hOrd
  have hfull := pad_uniform.comp_tendstoUniformlyOn (embed_uniform.comp_tendstoUniformlyOn htrace)
  have hc : ContinuousOn (fun q => pad (embed (referenceTangential d q))) K :=
    pad_uniform.continuous.comp_continuousOn
      (embed_uniform.continuous.comp_continuousOn ((reference_continuous d).mono hOrd))
  have h := weighted_uniform_zero hfull (hK.exists_bound_of_continuousOn hc)
  simpa only [Function.comp_def,← full_static_connection] using h

/-- Actual logarithmic boundary amplitude, meaningful here only off roots. -/
def ordinaryScalarReference (d : Data) (q : BoundaryPoint) : ℝ :=
  Real.log (boundaryModulus d q)

private theorem log_sqrt_derivative {r b : ℝ → ℝ} {r' b' t : ℝ}
    (hr : HasDerivAt r r' t) (hb : HasDerivAt b b' t)
    (hp : 0 < (r t)^2+(b t)^2) :
    HasDerivAt (fun u => Real.log (Real.sqrt ((r u)^2+(b u)^2)))
      ((r t*r'+b t*b')/((r t)^2+(b t)^2)) t := by
  have hn := ne_of_gt hp
  have hs := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hd := (((hr.pow 2).add (hb.pow 2)).sqrt hn).log hs
  convert hd using 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

theorem reference_is_log_derivative (d : Data) (q : BoundaryPoint)
    (hq : q∈ordinaryBoundary d) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => ordinaryScalarReference d (q+t • basis j.succ))
      (referenceTangential d q j) 0 := by
  let x : ℝ → ℝ := fun t => (q+t • basis j.succ) 1
  let w : ℝ → ℝ := fun t => (q+t • basis j.succ) 2
  have hx : HasDerivAt x (basis j.succ 1) 0 := by
    convert (hasDerivAt_const (0:ℝ) (q 1)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (basis j.succ 1)) using 1;
      simp [x,Pi.smul_apply]
  have hw : HasDerivAt w (basis j.succ 2) 0 := by
    convert (hasDerivAt_const (0:ℝ) (q 2)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (basis j.succ 2)) using 1;
      simp [w,Pi.smul_apply]
  have hp : 0 < (x 0^2-w 0^2-d.a^2)^2+(2*x 0*w 0)^2 := by
    change 0 < Real.sqrt _ at hq
    rw [Real.sqrt_pos,real_formula,imag_formula] at hq
    simpa [x,w,extendPoint] using hq
  have hd := log_sqrt_derivative (((hx.pow 2).sub (hw.pow 2)).sub_const (d.a^2))
    ((hx.const_mul 2).mul hw) hp
  convert hd using 1
  · funext t
    simp only [ordinaryScalarReference,boundaryModulus,real_formula,imag_formula,extendPoint]
    rfl
  · fin_cases j <;> simp [referenceTangential,x,w,basis,Pi.single_apply]

end KWTargetOrdinaryTrace
