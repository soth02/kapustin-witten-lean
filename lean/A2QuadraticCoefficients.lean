import A2AlignedQuadratic
import A1GeometryInverse
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.FunProp

/-! Regularity and uniform norm bounds for the actual aligned bilinear
coefficient. The only geometric input is ValidData; the small-parameter
Jacobian bounds are derived by the previously checked actual geometry. -/
noncomputable section
set_option maxHeartbeats 400000
namespace KWA2QuadraticCoefficients
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWStaticKWAlgebra KWAlignedAugmentedSource KWA1PullbackJets KWA1JetCoefficients
open KWA1BackgroundGlobal KWA1GeometryInverse KWA2QuadraticAlgebra KWA2AlignedQuadratic
open MeasureTheory Set
open scoped ContDiff
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

attribute [fun_prop] ContDiff
attribute [local fun_prop] contDiff_id contDiff_const ContDiff.comp contDiff_fst
  contDiff_snd contDiff_apply ContDiff.add ContDiff.sub ContDiff.neg ContDiff.mul
  ContDiff.smul ContDiff.sum ContDiff.prodMk

private theorem output_smooth : ContDiff ℝ (∞:WithTop ℕ∞) (fun J:Mat=>outputMap J) := by
  apply contDiff_clm_apply_iff.mpr
  intro x
  change ContDiff ℝ (∞:WithTop ℕ∞) (fun J:Mat=>pullbackValue J x)
  apply contDiff_pi.mpr; intro r
  apply contDiff_pi.mpr; intro k
  fin_cases r <;>
    simp [pullbackValue,Matrix.vecHead,Matrix.vecTail,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,minor]
  all_goals fun_prop

private theorem state_smooth (u:State) :
    ContDiff ℝ (∞:WithTop ℕ∞) (fun K:Mat=>statePull K u) := by
  apply ContDiff.prodMk
  all_goals
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro k
    change ContDiff ℝ (∞:WithTop ℕ∞) (fun K:Mat=>∑j:Fin 4,K j i * _)
    fun_prop

theorem finite_coefficient_smooth : ContDiff ℝ (∞:WithTop ℕ∞)
    (fun z:Mat×Mat=>finiteCoefficient z.1 z.2) := by
  apply contDiff_clm_apply_iff.mpr; intro u
  apply contDiff_clm_apply_iff.mpr; intro v
  simp only [finite_coefficient_apply]
  exact (output_smooth.comp contDiff_fst).clm_apply
    ((bilinear.contDiff.comp ((state_smooth u).comp contDiff_snd)).clm_apply
      ((state_smooth v).comp contDiff_snd))

attribute [local irreducible] finiteCoefficient

/-- Joint smoothness in amplitudes and the actual reference point. No
smoothness or existence of the scalar background is a premise. -/
theorem small_coefficient_smooth (d:Data) (hd:ValidData d) :
    ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho → ∀p:Point,
      ContDiffAt ℝ (∞:WithTop ℕ∞) (Function.uncurry (coefficient d)) (s,p) := by
  obtain ⟨r,hr,hm⟩ := small_matrixJet_smooth d hd
  refine ⟨r,hr,?_⟩
  intro s hs p
  have hj := hm s hs p
  have he : Function.uncurry (coefficient d) = fun z : Amplitude × Point =>
      finiteCoefficient (matrixJet d z.1 z.2).1 (matrixJet d z.1 z.2).2.1 := rfl
  rw [he]
  have hpair : ContDiffAt ℝ (∞:WithTop ℕ∞) (fun z:Amplitude×Point =>
      ((matrixJet d z.1 z.2).1,(matrixJet d z.1 z.2).2.1)) (s,p) :=
    hj.fst.prodMk hj.snd.fst
  exact finite_coefficient_smooth.contDiffAt.comp (s,p) hpair

/-- Actual coefficient regularity on the half-space with its actual
restricted Lebesgue measure. The proof in fact obtains global continuity
of this purely geometric coefficient for each sufficiently small amplitude. -/
theorem small_coefficient_regular (d:Data) (hd:ValidData d) :
    ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      Continuous (coefficient d s) ∧
      AEStronglyMeasurable (coefficient d s) halfSpaceMeasure := by
  obtain ⟨r,hr,h⟩ := small_coefficient_smooth d hd
  refine ⟨r,hr,?_⟩
  intro s hs
  have hc : Continuous (coefficient d s) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ((h s hs p).comp p (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  exact ⟨hc,hc.aestronglyMeasurable⟩

private theorem matrices_bound (M:ℝ) : ∃C:ℝ,0≤C ∧ ∀J K:Mat,
    ‖J‖≤M → ‖K‖≤M → ‖finiteCoefficient J K‖≤C := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Mat×Mat) M).exists_bound_of_continuousOn
    (E := State→L[ℝ]State→L[ℝ]Value)
    (f := fun z:Mat×Mat=>finiteCoefficient z.1 z.2)
    finite_coefficient_smooth.continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro J K hJ hK
  apply (hB (J,K) ?_).trans (le_max_left _ _)
  simpa [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] using max_le hJ hK

/-- A single coefficient constant and amplitude radius work on the entire
half-space. In particular no field/source bound is supplied as a premise. -/
theorem small_coefficient_bound (d:Data) (hd:ValidData d) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ∀p:Point,p∈halfSpace → ‖coefficient d s p‖≤C := by
  obtain ⟨B,hB,r,hr,hM⟩ := uniform_matrix_bounds d hd
  obtain ⟨C,hC,hbound⟩ := matrices_bound (1+B)
  refine ⟨C,hC,min r 1,lt_min hr zero_lt_one,?_⟩
  intro s hs p hp
  have hsm : amplitudeSize s<r := hs.trans_le (min_le_left _ _)
  have hs1 : amplitudeSize s≤1 := (hs.trans_le (min_le_right _ _)).le
  have hJ := (hM s hsm p hp).1
  have hK := (hM s hsm p hp).2.1
  have hm (L:Mat) (hL:‖L-1‖≤B*amplitudeSize s) : ‖L‖≤1+B := by
    calc
      _ ≤ ‖L-1‖+‖(1:Mat)‖ := by
        have he:L=(L-1)+1:=by abel
        conv_lhs=>rw [he]
        exact norm_add_le _ _
      _ ≤ B*amplitudeSize s+1 := add_le_add hL (by simp)
      _ ≤ 1+B := by nlinarith [mul_le_mul_of_nonneg_left hs1 hB]
  exact hbound _ _ (hm _ hJ) (hm _ hK)

/-- Combined inputs for a variable-coefficient bilinear L4-by-L4 map.
The radius is independent of the exponent and of all correction fields. -/
theorem small_coefficient_package (d:Data) (hd:ValidData d) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      AEStronglyMeasurable (coefficient d s) halfSpaceMeasure ∧
      ∀p:Point,p∈halfSpace → ‖coefficient d s p‖≤C := by
  obtain ⟨C,hC,rb,hrb,hb⟩ := small_coefficient_bound d hd
  obtain ⟨rm,hrm,hm⟩ := small_coefficient_regular d hd
  refine ⟨C,hC,min rb rm,lt_min hrb hrm,?_⟩
  intro s hs
  exact ⟨(hm s (hs.trans_le (min_le_right _ _))).2,
    hb s (hs.trans_le (min_le_left _ _))⟩


/-- The normalized quadratic coefficient retains one copy of the actual
height weight, after both correction values have been normalized. -/
def weightedCoefficient (d:Data) (s:Amplitude) (nu:ℝ) (p:Point) :
    State→L[ℝ]State→L[ℝ]Value := weight nu (p 3) • coefficient d s p

theorem weighted_coefficient_core (d:Data) (s:Amplitude) (nu:ℝ)
    (u:Correction) (hg:ValidGeometry d s) (p:Point) (hp:p∈halfSpace) :
    KWWeightedAugmentedSource.weightedOutput nu (alignedQuadratic d s u) p=
      weightedCoefficient d s nu p
        (correctionValue (weightedCorrection nu u) p)
        (correctionValue (weightedCorrection nu u) p) :=
  weighted_aligned_quadratic d s u hg nu p hp

private theorem weight_continuousOn (nu:ℝ) :
    ContinuousOn (fun p:Point=>weight nu (p 3)) halfSpace := by
  have hq : ContinuousOn (fun p:Point=>p 3/(1+p 3)) halfSpace := by
    apply ContinuousOn.div (continuous_apply 3).continuousOn
      (continuousOn_const.add (continuous_apply 3).continuousOn)
    intro p hp
    have hy:0<p 3:=hp
    linarith
  exact hq.rpow_const (fun p hp=>Or.inl
    (ne_of_gt (div_pos hp (by have hy:0<p 3:=hp; linarith))))

/-- Uniform actual weighted coefficient package for the bilinear L4-to-L2
consumer. The constants precede amplitudes, exponents and all points. -/
theorem small_weighted_coefficient_package (d:Data) (hd:ValidData d) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ∀nu:ℝ,0≤nu →
      AEStronglyMeasurable (weightedCoefficient d s nu) halfSpaceMeasure ∧
      ∀p:Point,p∈halfSpace → ‖weightedCoefficient d s nu p‖≤C := by
  obtain ⟨C,hC,rb,hrb,hb⟩ := small_coefficient_bound d hd
  obtain ⟨rm,hrm,hm⟩ := small_coefficient_regular d hd
  refine ⟨C,hC,min rb rm,lt_min hrb hrm,?_⟩
  intro s hs nu hnu
  have hc : ContinuousOn (weightedCoefficient d s nu) halfSpace :=
    (weight_continuousOn nu).smul
      ((hm s (hs.trans_le (min_le_right _ _))).1.continuousOn)
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  refine ⟨hc.aestronglyMeasurable hH,?_⟩
  intro p hp
  have hw := weight_bounds nu hnu p hp
  have hb' := hb s (hs.trans_le (min_le_left _ _)) p hp
  apply (weightedCoefficient d s nu p).opNorm_le_bound₂ hC
  intro u v
  change ‖weight nu (p 3) • coefficient d s p u v‖≤C*‖u‖*‖v‖
  have hv := (coefficient d s p).le_of_opNorm₂_le_of_le hb' (le_refl ‖u‖) (le_refl ‖v‖)
  calc
    _ = weight nu (p 3)*‖coefficient d s p u v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw.1]
    _ ≤ 1*‖coefficient d s p u v‖ :=
      mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
    _ ≤ C*‖u‖*‖v‖ := by simpa only [one_mul] using hv


end KWA2QuadraticCoefficients
