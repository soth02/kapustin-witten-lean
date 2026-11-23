import Input3NormalFluxDerivative
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545 GmOffDiagSym159
open Input3AllPeriodSeparation (profile profile_matrix Label)
open Input3AllPeriod (generator symbol frequency)
open Input3OriginalProjectors (band)
open MWLitLprimePhysicalLinearMap772 (Mop B1op lphysSlab)
open MWLitSpModeOdeIffLphysSlabLean805 (transpose_mul_M3 flat_Mop flat_B1op)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

private theorem cast_mul (B C : Matrix (Fin 24) (Fin 24) ℚ) : cR (B*C)=cR B*cR C := by
  change (Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix (B*C)=_
  exact map_mul _ _ _

private theorem normal_inv : cR (KWXprimeU0.M 3).transpose*cR (KWXprimeU0.M 3)=1 := by
  rw [←cast_mul,transpose_mul_M3];exact (Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix.map_one

private theorem normal_B : cR (KWXprimeU0.M 3).transpose*cR KWXprimeU0.B1= -Ac := by
  rw [←cast_mul];change _ = -cR (-(KWXprimeU0.M 3).transpose*KWXprimeU0.B1)
  rw [Matrix.neg_mul];change _ = -(Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix (-_)
  rw [map_neg,neg_neg];rfl

theorem normal_rows (k : ℕ) (n : Label) {U : Point→St} (h : ContinuousOn U Slab) {y : ℝ} (hy : y∈band) :
    (cR (KWXprimeU0.M 3).transpose).mulVec (fourierRows k n U y)=(generator k n y).mulVec (profile k U y n) := by
  let T := cR (KWXprimeU0.M 3).transpose
  let Z := profile k U y n
  have hh (i : Fin 4) := profile_matrix k _ _ (flat_Mop i) U h hy n
  have hB := profile_matrix k _ _ flat_B1op U h hy n
  have e (j : Fin 3) : T.mulVec ((cR (KWXprimeU0.M j.castSucc)).mulVec Z)=(Jc j).mulVec Z := by
    rw [Matrix.mulVec_mulVec,Jc,cast_mul]
  have b : T.mulVec ((cR KWXprimeU0.B1).mulVec Z)= -(Ac.mulVec Z) := by rw [Matrix.mulVec_mulVec,normal_B,Matrix.neg_mulVec]
  have fr (j : Fin 3) : frequencyRow k n j.castSucc = -(Complex.I*(frequency k n j:ℂ)) := by
    simp only [frequencyRow,Fin.snoc_castSucc,frequency,Pi.neg_apply];push_cast;ring
  have tang (j : Fin 3) : T.mulVec (frequencyRow k n j.castSucc • (cR (KWXprimeU0.M j.castSucc)).mulVec Z)=
      (-(Complex.I*(frequency k n j:ℂ))) • (Jc j).mulVec Z := by rw [Matrix.mulVec_smul,e,fr]
  change T.mulVec _ = _
  simp only [fourierRows,hh,hB] 
  rw [Fin.sum_univ_castSucc]
  simp only [frequencyRow,Fin.snoc_last,zero_smul,add_zero] 
  change T.mulVec ((∑ j : Fin 3, frequencyRow k n j.castSucc • (cR (KWXprimeU0.M j.castSucc)).mulVec Z)-
    ((y⁻¹:ℝ):ℂ) • (cR KWXprimeU0.B1).mulVec Z)=_
  simp only [Fin.sum_univ_three,Matrix.mulVec_sub,Matrix.mulVec_add]
  rw [tang 0,tang 1,tang 2,Matrix.mulVec_smul,b]
  simp only [generator,symbol,Fin.sum_univ_three,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.neg_mulVec,
    smul_neg,neg_smul,smul_add,smul_smul,neg_mul,Z]
  abel

theorem differentiate_matrix (T : Matrix (Fin 24) (Fin 24) ℂ) {w : ℝ→Fin 24→ℂ} {w' : Fin 24→ℂ} {y : ℝ}
    (d : HasDerivAt w w' y) : HasDerivAt (fun t => T.mulVec (w t)) (T.mulVec w') y := by
  apply hasDerivAt_pi.mpr;intro i
  simpa only [Matrix.mulVec,dotProduct] using HasDerivAt.sum
    (u:=Finset.univ) (fun j _ => (hasDerivAt_pi.mp d j).const_mul (T i j))

/-- The literal Fourier ODE on every interior slice for a merely differentiable
periodic physical kernel. Integrability is required only for the sum of the flux
derivatives, which the physical equation identifies with a continuous field. -/
theorem physical_ode (k : ℕ) (n : Label) {U : Point→St} (h : DifferentiableOn ℝ U Slab)
    (hp : PeriodicInterior k U) (hz : EqOn (lphysSlab U) 0 (Q0box k)) {y : ℝ} (hy : y∈band) :
    HasDerivAt (fun t => profile k U t n) ((generator k n y).mulVec (profile k U y n)) y := by
  let T := cR (KWXprimeU0.M 3).transpose
  have H := differentiate_matrix T (normal_derivative k n h hp hz hy)
  have eq (t : ℝ) (ht : t∈band) : T.mulVec (profile k (fun p => Mop 3 (U p)) t n)=profile k U t n := by
    rw [profile_matrix k _ _ (flat_Mop 3) U h.continuousOn ht n,Matrix.mulVec_mulVec,normal_inv,Matrix.one_mulVec]
  have he : (fun t => profile k U t n)=ᶠ[𝓝 y] fun t => T.mulVec (profile k (fun p => Mop 3 (U p)) t n) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht using (eq t ht).symm
  exact (H.congr_of_eventuallyEq he).congr_deriv (normal_rows k n h.continuousOn hy)

/-- The station's exact original kernel has the complete homogeneous Fourier
ODE with no imported general elliptic regularity or boundary trace. -/
theorem kernel_ode {k : ℕ} {lam : ℝ} {u : MState k} (hu : u∈KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (n : Label) {s : ℝ} (hs : s∈band) : HasDerivAt (fun y => profile k (lift k u) y n)
      ((generator k n s).mulVec (profile k (lift k u) s n)) s :=
  physical_ode k n hu.1.1 (Input3Period.lift_per k u) (Input3CutEnergy.true_operator hu) hs

theorem kernel_propagation {k : ℕ} {lam : ℝ} {u : MState k} (hl : -1≤lam)
    (hu : u∈KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam) (n : Label) {y b : ℝ} (hy : y∈band) (hb : b∈band) :
    profile k (lift k u) y n= -(Input3AllPeriod.branch false k n y b).mulVec (profile k (lift k u) b n) := by
  obtain ⟨s,hs,hz,hf⟩ := Input3CutEnergy.good_radii hl hu.1
  exact Input3CutEnergy.propagate (fun _ h => kernel_ode hu n h)
    (fun j => ⟨(hs j).1,by linarith [(hs j).2]⟩) hz (hf n) hy hb

end Input3EnergyDivergence
