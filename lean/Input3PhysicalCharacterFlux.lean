import Input3CutEnergyPropagation
import Input3AllPeriodWaveRegularity
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3AllPeriod (frequency horizontal phase_line phase_deriv horizontal_axis horizontal_vertical)
open Input3AllPeriodSeparation (Label Space)
open CubeOrthogonality1160 (phase)
open Input3SourceModes (coord)
open MWLitLprimePhysicalLinearMap772 (Mop B1op lphysSlab Jop_apply)
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

noncomputable def character (k : ℕ) (n : Label) (p : Point) := phase (a k) (-n) (horizontal p)
noncomputable def frequencyRow (k : ℕ) (n : Label) : Fin 4 → ℂ :=
  Fin.snoc (fun j => Complex.I * (frequency k (-n) j : ℂ)) 0

theorem character_diff (k : ℕ) (n : Label) : Differentiable ℝ (character k n) :=
  (Input3AllPeriodRealization.phase_smooth k (-n)).differentiable le_rfl

theorem character_per (k : ℕ) (n : Label) (j : Fin 3) (p : Point) :
    character k n (p+Pi.single j.castSucc (2*a k))=character k n p := by
  have hu : (Pi.single j.castSucc (2*a k) : Point)=(2*a k) • (Pi.single j.castSucc (1:ℝ) : Point) := by
    funext i;by_cases h : i=j.castSucc
    · subst i;simp
    · simp [Pi.single_eq_of_ne h]
  have ht : Complex.I*(frequency k (-n) j:ℂ)*((2*a k:ℝ):ℂ)=((-n) j : ℂ)*(2*Real.pi*Complex.I) := by
    unfold frequency;push_cast;field_simp [Complex.ofReal_ne_zero.mpr (a_pos k).ne'];ring
  rw [character,hu,horizontal_axis,phase_line,ht,Complex.exp_int_mul_two_pi_mul_I,mul_one];rfl

theorem character_slot (k : ℕ) (n : Label) (p : Point) (i : Fin 4) :
    fderiv ℝ (character k n) p (Pi.single i 1)=frequencyRow k n i*character k n p := by
  rw [←(character_diff k n p).lineDeriv_eq_fderiv]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change deriv (fun t : ℝ => phase (a k) (-n) (horizontal (p+t • (Pi.single 3 1:Point)))) 0=0*_
    simp only [horizontal_vertical,deriv_const,zero_mul]
  · simp only [lineDeriv,character,horizontal_axis,frequencyRow,Fin.snoc_castSucc]
    exact (phase_deriv k (-n) (horizontal p) j).deriv

noncomputable def flux (k : ℕ) (n : Label) (l : Fin 24) (U : Point→St) (i : Fin 4) (p : Point) :=
  character k n p*coord l (Mop i (U p))

noncomputable def bulk (k : ℕ) (n : Label) (l : Fin 24) (U : Point→St) (p : Point) :=
  (∑ i : Fin 4, frequencyRow k n i*flux k n l U i p)-
    character k n p*((p 3)⁻¹:ℝ)*coord l (B1op (U p))

theorem flux_diff (k : ℕ) (n : Label) (l : Fin 24) {U : Point→St} (h : DifferentiableOn ℝ U Slab) (i : Fin 4) :
    DifferentiableOn ℝ (flux k n l U i) Slab := (character_diff k n).differentiableOn.mul
      (((coord l).comp (Mop i).toContinuousLinearMap).differentiable.comp_differentiableOn h)

theorem flux_per (k : ℕ) (n : Label) (l : Fin 24) {U : Point→St} (h : PeriodicInterior k U)
    (j : Fin 3) (p : Point) (hp : p∈Slab) : flux k n l U j.castSucc (p+Pi.single j.castSucc (2*a k))=flux k n l U j.castSucc p := by
  rw [flux,character_per,show U (p+Pi.single j.castSucc (2*a k))=U p from h p hp j];rfl

theorem bulk_cont (k : ℕ) (n : Label) (l : Fin 24) {U : Point→St} (h : DifferentiableOn ℝ U Slab) :
    ContinuousOn (bulk k n l U) Slab := by
  have hi : ContinuousOn (fun p : Point => ((p 3)⁻¹:ℝ)) Slab := (continuous_apply (3:Fin 4)).continuousOn.inv₀ (fun p hp => hp.1.ne')
  exact (continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul (flux_diff k n l h i).continuousOn)).sub
    (((character_diff k n).continuous.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hi)).mul
      (((coord l).comp B1op.toContinuousLinearMap).continuous.comp_continuousOn h.continuousOn))

theorem divergence (k : ℕ) (n : Label) (l : Fin 24) {U : Point→St} {p : Point}
    (h : DifferentiableAt ℝ U p) (hzero : lphysSlab U p=0) :
    (∑ i, fderiv ℝ (flux k n l U i) p (Pi.single i 1))=bulk k n l U p := by
  have hd (i : Fin 4) : fderiv ℝ (flux k n l U i) p (Pi.single i 1)=
      frequencyRow k n i*flux k n l U i p+character k n p*coord l (Mop i (fderiv ℝ U p (Pi.single i 1))) := by
    let A := (coord l).comp (Mop i).toContinuousLinearMap
    have H := (character_diff k n p).hasFDerivAt.mul (A.hasFDerivAt.comp p h.hasFDerivAt)
    change fderiv ℝ (fun q => character k n q*(A ∘ U) q) p _=_
    rw [H.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      character_slot,Function.comp_apply,smul_eq_mul,flux,A,LinearMap.coe_toContinuousLinearMap']
    ring
  have e : (∑ i, Mop i (fderiv ℝ U p (Pi.single i 1)))= -((p 3)⁻¹ • B1op (U p)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [lphysSlab,Jop_apply] using hzero
  simp only [hd,Finset.sum_add_distrib,←Finset.mul_sum,←map_sum,e,map_neg,map_smul,Complex.real_smul,bulk]
  ring

end Input3EnergyDivergence
