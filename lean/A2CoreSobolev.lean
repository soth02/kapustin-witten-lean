import WeightedAugmentedSource
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! Four-dimensional Sobolev on the actual compact interior coefficient core.
The right side is the staged Euclidean derivative/Hardy energy. -/
noncomputable section
namespace KWA2CoreSobolev
open KWTargetPerturbation KWTargetEnergy
open KWStaticKWDerivatives (coordDeriv)
open KWStaticKWAlgebra MeasureTheory Set
open scoped ENNReal NNReal ContDiff

def Core (v:Correction) : Prop :=
  ContDiff ℝ (∞:WithTop ℕ∞) (correctionValue v) ∧
  HasCompactSupport (correctionValue v) ∧ tsupport (correctionValue v)⊆halfSpace

private theorem derivative_square_le_field (A:Field) (p:Point) (axis i:Fin 4) (k:Fin 3) :
    (coordDeriv (fun q=>A q i k) p axis)^2≤fieldDensity A p := by
  have h1: (coordDeriv (fun q=>A q i k) p axis)^2≤
      ∑a:Fin 4,(coordDeriv (fun q=>A q i k) p a)^2 :=
    Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ _)
  have h2:(∑a:Fin 4,(coordDeriv (fun q=>A q i k) p a)^2)≤
      (∑a:Fin 4,(coordDeriv (fun q=>A q i k) p a)^2)+(A p i k/p 3)^2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have h3:((∑a:Fin 4,(coordDeriv (fun q=>A q i k) p a)^2)+(A p i k/p 3)^2)≤
      ∑j:Fin 3,((∑a:Fin 4,(coordDeriv (fun q=>A q i j) p a)^2)+(A p i j/p 3)^2) := by
    apply Finset.single_le_sum (s:=Finset.univ) (a:=k)
    · intro j hj
      exact add_nonneg (Finset.sum_nonneg (fun a ha=>sq_nonneg _)) (sq_nonneg _)
    · exact Finset.mem_univ k
  apply ((h1.trans h2).trans h3).trans
  unfold fieldDensity
  apply Finset.single_le_sum (s:=Finset.univ) (a:=i)
  · intro j hj
    exact Finset.sum_nonneg (fun k hk=>add_nonneg
      (Finset.sum_nonneg (fun a ha=>sq_nonneg _)) (sq_nonneg _))
  · exact Finset.mem_univ i

private theorem field_nonneg (A:Field) (p:Point) : 0≤fieldDensity A p := by
  unfold fieldDensity
  positivity

private theorem coordinate_line (p:Point) (axis:Fin 4) :
    HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj:j=axis
  · subst j
    simpa [coordinateVector] using hasDerivAt_id (p axis)
  · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
      hasDerivAt_const (p axis) (p j)

private theorem coordinate_fderiv (v:Correction) (p:Point)
    (hd:DifferentiableAt ℝ (correctionValue v) p) (axis i:Fin 4) (k:Fin 3) :
    (fderiv ℝ (correctionValue v) p (coordinateVector axis)).1 i k=
      coordDeriv (fun q=>v.1 q i k) p axis ∧
    (fderiv ℝ (correctionValue v) p (coordinateVector axis)).2 i k=
      coordDeriv (fun q=>v.2 q i k) p axis := by
  have hl:=hd.hasFDerivAt.comp_hasDerivAt_of_eq (p axis) (coordinate_line p axis) (by simp)
  exact ⟨((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hl.fst) i)) k).deriv.symm,
    ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hl.snd) i)) k).deriv.symm⟩

private theorem axis_bound (v:Correction) (p:Point)
    (hd:DifferentiableAt ℝ (correctionValue v) p) (axis:Fin 4) :
    ‖fderiv ℝ (correctionValue v) p (coordinateVector axis)‖≤Real.sqrt (density v p) := by
  have hn:=Real.sqrt_nonneg (density v p)
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro k
    rw [(coordinate_fderiv v p hd axis i k).1,Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hn).mp
    simpa only [sq_abs,Real.sq_sqrt (density_nonneg v p)] using
      (derivative_square_le_field v.1 p axis i k).trans
        (le_add_of_nonneg_right (field_nonneg v.2 p))
  · apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro k
    rw [(coordinate_fderiv v p hd axis i k).2,Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hn).mp
    simpa only [sq_abs,Real.sq_sqrt (density_nonneg v p)] using
      (derivative_square_le_field v.2 p axis i k).trans
        (le_add_of_nonneg_left (field_nonneg v.1 p))

private theorem derivative_bound (v:Correction) (p:Point)
    (hd:DifferentiableAt ℝ (correctionValue v) p) :
    ‖fderiv ℝ (correctionValue v) p‖≤4*Real.sqrt (density v p) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz:z=∑a:Fin 4,z a • coordinateVector a := by
    ext i
    simp [coordinateVector,Finset.sum_apply,Pi.single_apply]
  calc
    ‖fderiv ℝ (correctionValue v) p z‖=
        ‖∑a:Fin 4,z a • fderiv ℝ (correctionValue v) p (coordinateVector a)‖ := by
      conv_lhs => rw [hz]
      rw [map_sum]
      simp only [map_smul]
    _≤∑a:Fin 4,‖z a‖*‖fderiv ℝ (correctionValue v) p (coordinateVector a)‖ := by
      simpa only [norm_smul] using norm_sum_le (Finset.univ)
        (fun a=>z a • fderiv ℝ (correctionValue v) p (coordinateVector a))
    _≤∑a:Fin 4,‖z‖*Real.sqrt (density v p) := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul (norm_le_pi_norm z a) (axis_bound v p hd a)
        (norm_nonneg _) (norm_nonneg _)
    _=4*Real.sqrt (density v p)*‖z‖ := by simp; ring

theorem density_sqrt_L2 (v:Correction) :
    eLpNorm (fun p=>Real.sqrt (density v p)) 2 halfSpaceMeasure=energy v := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num [energy,energySquared]
  congr 1
  apply lintegral_congr
  intro p
  rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [←ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    Real.sq_sqrt (density_nonneg v p)]

theorem core_derivative_energy (v:Correction) (hv:Core v) :
    eLpNorm (fderiv ℝ (correctionValue v)) 2 volume≤4*energy v := by
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  let g:Point→ℝ:=halfSpace.indicator (fun p=>Real.sqrt (density v p))
  have hbound:∀p,‖fderiv ℝ (correctionValue v) p‖≤4*‖g p‖ := by
    intro p
    by_cases hp:p∈halfSpace
    · simpa [g,hp,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using
        derivative_bound v p ((hv.1.differentiable (by simp)).differentiableAt)
    · have hnot:p∉tsupport (correctionValue v):=fun h=>hp (hv.2.2 h)
      rw [fderiv_of_not_mem_tsupport ℝ hnot]
      simp [g,hp]
  have h:=eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ:=volume) (p:=2)
    (Filter.Eventually.of_forall hbound)
  simp only [g,eLpNorm_indicator_eq_eLpNorm_restrict hH,ENNReal.ofReal_ofNat] at h
  change eLpNorm (fderiv ℝ (correctionValue v)) 2 volume ≤
    4 * eLpNorm (fun p=>Real.sqrt (density v p)) 2 halfSpaceMeasure at h
  simpa only [density_sqrt_L2,
    ENNReal.ofReal_ofNat] using h

def sobolevConstant : ℝ≥0 :=
  4*SNormLESNormFDerivOfEqConst (Fields×Fields) (volume:Measure Point) 2

theorem core_sobolev (v:Correction) (hv:Core v) :
    eLpNorm (correctionValue v) 4 halfSpaceMeasure≤sobolevConstant*energy v := by
  have hs:=eLpNorm_le_eLpNorm_fderiv_of_eq (volume:Measure Point)
    (hv.1.of_le (by simp):ContDiff ℝ 1 (correctionValue v)) hv.2.1
    (p:=2) (p':=4) (by norm_num) (by simp [Point,KWStaticKWDerivatives.Point])
    (by norm_num [Point,KWStaticKWDerivatives.Point])
  calc
    _≤eLpNorm (correctionValue v) 4 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _≤_ := hs
    _≤_ := mul_le_mul_left' (core_derivative_energy v hv) _
    _=sobolevConstant*energy v := by simp [sobolevConstant]; ring

end KWA2CoreSobolev
