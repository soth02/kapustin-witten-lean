import Input3EnergyKernelPhysicalODE
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3AllPeriodSeparation (profile Label Space profile_matrix)
open Input3OriginalProjectors (band)
open Input3PhysicalKernel (pt)
open Input3AllPeriod (generator)
open CubeOrthogonality1160 (Q)
open Input3SourceModes (coord)
open MWLitLprimePhysicalLinearMap772 (Mop B1op lphysSlab Jop_apply)
open GmOffDiagSym159 (cR)
open Input3EnergyDivergence
open scoped Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ForcedFlux

noncomputable def sourceRow (k : ℕ) (n : Label) (l : Fin 24) (F : Point→St) (p : Point) :=
  character k n p*coord l (F p)

theorem source_cont (k : ℕ) (n : Label) (l : Fin 24) {F : Point→St} (hF : ContinuousOn F Slab) :
    ContinuousOn (sourceRow k n l F) Slab := (character_diff k n).continuous.continuousOn.mul
      ((coord l).continuous.comp_continuousOn hF)

theorem source_read (k : ℕ) (n : Label) (l : Fin 24) (F : Point→St) (y : ℝ) :
    normalization k*(∫ x in Q (a k),sourceRow k n l F (pt x y))=profile k F y n l := by
  simp only [normalization,profile,Input3AllPeriodSeparation.chartCoefficient,Input3AllPeriodSeparation.coefficient,
    sourceRow,character,horizontal_pt]

theorem divergence_source (k : ℕ) (n : Label) (l : Fin 24) {U F : Point→St} {p : Point}
    (h : DifferentiableAt ℝ U p) (hF : lphysSlab U p=F p) :
    (∑ i, fderiv ℝ (flux k n l U i) p (Pi.single i 1))=bulk k n l U p+sourceRow k n l F p := by
  have hd (i : Fin 4) : fderiv ℝ (flux k n l U i) p (Pi.single i 1)=
      frequencyRow k n i*flux k n l U i p+character k n p*coord l (Mop i (fderiv ℝ U p (Pi.single i 1))) := by
    let A := (coord l).comp (Mop i).toContinuousLinearMap
    have H := (character_diff k n p).hasFDerivAt.mul (A.hasFDerivAt.comp p h.hasFDerivAt)
    change fderiv ℝ (fun q => character k n q*(A ∘ U) q) p _=_
    rw [H.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      character_slot,Function.comp_apply,smul_eq_mul,flux,A,LinearMap.coe_toContinuousLinearMap']
    ring
  have e : (∑ i, Mop i (fderiv ℝ U p (Pi.single i 1)))=F p-(p 3)⁻¹ • B1op (U p) := by
    apply eq_sub_of_add_eq
    simpa only [lphysSlab,Jop_apply] using hF
  simp only [hd,Finset.sum_add_distrib,←Finset.mul_sum,←map_sum,e,map_sub,map_smul,Complex.real_smul,bulk,sourceRow]
  ring

theorem normal_source (k : ℕ) (n : Label) {U F : Point→St} (h : DifferentiableOn ℝ U Slab)
    (hp : PeriodicInterior k U) (hF : ContinuousOn F Slab) (he : EqOn (lphysSlab U) F (Q0box k))
    {y : ℝ} (hy : y∈band) :
    HasDerivAt (fun t => profile k (fun p => Mop 3 (U p)) t n) (fourierRows k n U y+profile k F y n) y := by
  apply hasDerivAt_pi.mpr
  intro l
  let W := fun p => bulk k n l U p+sourceRow k n l F p
  have d := derivative_of_flux k (flux k n l U) (flux_diff k n l h) (flux_per k n l hp) W
    ((bulk_cont k n l h).add (source_cont k n l hF)) (fun p hq =>
      divergence_source k n l ((h p hq.2).differentiableAt (Slab_open.mem_nhds hq.2)) (he hq)) hy
  have h1 := CubeOrthogonality1160.integrableOn_Q_of_continuous (a k) (slice_horizontal (bulk_cont k n l h) hy)
  have h2 := CubeOrthogonality1160.integrableOn_Q_of_continuous (a k) (slice_horizontal (source_cont k n l hF) hy)
  simpa only [W,integral_add h1 h2,mul_add,bulk_read k n l h hy,source_read,flux_read,Pi.add_apply] using d.const_mul (normalization k)

theorem physical_ode (k : ℕ) (n : Label) {U F : Point→St} (h : DifferentiableOn ℝ U Slab)
    (hp : PeriodicInterior k U) (hF : ContinuousOn F Slab) (he : EqOn (lphysSlab U) F (Q0box k))
    {y : ℝ} (hy : y∈band) :
    HasDerivAt (fun t => profile k U t n) ((generator k n y).mulVec (profile k U y n)+
      (cR (KWXprimeU0.M 3).transpose).mulVec (profile k F y n)) y := by
  let T := cR (KWXprimeU0.M 3).transpose
  have H := differentiate_matrix T (normal_source k n h hp hF he hy)
  have inv : cR (KWXprimeU0.M 3).transpose*cR (KWXprimeU0.M 3)=1 := by
    let f : Matrix (Fin 24) (Fin 24) ℚ →+* Matrix (Fin 24) (Fin 24) ℂ := (Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix
    change f _*f _ =1
    rw [←map_mul,MWLitSpModeOdeIffLphysSlabLean805.transpose_mul_M3,map_one]
  have eq (t : ℝ) (ht : t∈band) : T.mulVec (profile k (fun p => Mop 3 (U p)) t n)=profile k U t n := by
    rw [profile_matrix k _ _ (MWLitSpModeOdeIffLphysSlabLean805.flat_Mop 3) U h.continuousOn ht n,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  have eh : (fun t => profile k U t n)=ᶠ[𝓝 y] fun t => T.mulVec (profile k (fun p => Mop 3 (U p)) t n) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht using (eq t ht).symm
  apply (H.congr_of_eventuallyEq eh).congr_deriv
  rw [Matrix.mulVec_add,normal_rows k n h.continuousOn hy]

end Input3ForcedFlux
