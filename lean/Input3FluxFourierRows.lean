import Input3PhysicalCharacterFlux
import Input3SliceIntegralContinuity
open MeasureTheory Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3AllPeriodSeparation (profile chartCoefficient coefficient Label Space)
open Input3OriginalProjectors (band)
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriod (horizontal)
open CubeOrthogonality1160 (phase Q integrableOn_Q_of_continuous)
open Input3SourceModes (coord)
open MWLitLprimePhysicalLinearMap772 (Mop B1op)
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

noncomputable def normalization (k : ℕ) : ℂ := (((2*a k)^3 : ℝ)⁻¹ : ℝ)
noncomputable def fourierRows (k : ℕ) (n : Label) (U : Point→St) (y : ℝ) :=
  (∑ i : Fin 4, frequencyRow k n i • profile k (fun p => Mop i (U p)) y n)-
    ((y⁻¹:ℝ):ℂ) • profile k (fun p => B1op (U p)) y n

theorem horizontal_pt (x : Space) (y : ℝ) : horizontal (pt x y)=x := by
  funext j;simp only [horizontal,pt,Fin.snoc_castSucc]

theorem flux_read (k : ℕ) (n : Label) (l : Fin 24) (U : Point→St) (i : Fin 4) (y : ℝ) :
    normalization k*(∫ x in Q (a k),flux k n l U i (pt x y))=
      profile k (fun p => Mop i (U p)) y n l := by
  simp only [normalization,profile,chartCoefficient,coefficient,flux,character,horizontal_pt]

theorem bulk_read (k : ℕ) (n : Label) (l : Fin 24) {U : Point→St} (h : DifferentiableOn ℝ U Slab)
    {y : ℝ} (hy : y∈band) :
    normalization k*(∫ x in Q (a k),bulk k n l U (pt x y))=fourierRows k n U y l := by
  have hflux (i : Fin 4) : Continuous (fun x : Space => flux k n l U i (pt x y)) :=
    slice_horizontal (flux_diff k n l h i).continuousOn hy
  have hf (i : Fin 4) : IntegrableOn (fun x : Space => frequencyRow k n i*flux k n l U i (pt x y)) (Q (a k)) :=
    integrableOn_Q_of_continuous _ (continuous_const.mul (hflux i))
  let V := fun p : Point => B1op (U p)
  have cv := B1op.toContinuousLinearMap.continuous.comp_continuousOn h.continuousOn
  have cB : Continuous (fun x : Space => phase (a k) (-n) x*coord l (V (pt x y))) :=
    (CubeOrthogonality1160.continuous_phase _ _).mul ((coord l).continuous.comp (Input3OriginalProjectors.slice_cont _ cv hy))
  have e (x : Space) : bulk k n l U (pt x y) =
      (∑ i,frequencyRow k n i*flux k n l U i (pt x y))-
      ((y⁻¹:ℝ):ℂ)*(phase (a k) (-n) x*coord l (V (pt x y))) := by
    simp only [bulk,V,character,pt_height,horizontal_pt];ring
  simp_rw [e]
  rw [integral_sub (integrable_finset_sum _ (fun i _ => hf i)) (integrableOn_Q_of_continuous _ (continuous_const.mul cB)),
    integral_finset_sum _ (fun i _ => hf i),integral_const_mul,mul_sub,Finset.mul_sum]
  simp only [fourierRows,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,←flux_read, mul_left_comm]
  · change normalization k*(_*_) = _*(normalization k*_)
    ring

end Input3EnergyDivergence
