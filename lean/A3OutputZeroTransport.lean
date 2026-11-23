import A3JacobianInverse
import A1JetCoefficients

noncomputable section
set_option maxHeartbeats 0
namespace KWA3OutputZeroTransport
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy
open KWAlignedAugmentedSource KWA1JetCoefficients KWA3WeakCoordinateMeasure
open KWA3JacobianInverse MeasureTheory Set Filter
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

/-- Exterior-square pullback reverses matrix composition, while the two
scalar output rows remain unchanged. All eight rows are retained. -/
theorem pullbackValue_comp (J K : Matrix (Fin 4) (Fin 4) ℝ) (E : Value) :
    pullbackValue K (pullbackValue J E) = pullbackValue (J * K) E := by
  ext r k
  fin_cases r <;>
    simp [pullbackValue,minor,pairFirst,pairSecond,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_zero,
      smul_eq_mul] <;> ring

/-- Exact inverse of the finite output transport, not an operator inverse. -/
theorem outputMap_leftInverse (J K : Matrix (Fin 4) (Fin 4) ℝ)
    (hJK : J*K=1) (E : Value) : outputMap K (outputMap J E) = E := by
  change pullbackValue K (pullbackValue J E) = E
  rw [pullbackValue_comp,hJK,pullback_identity]

/-- Positive height weight and the actual exterior-square Jacobian cannot
hide a nonzero physical augmented output at the corresponding point. -/
theorem weighted_output_zero_at (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (p : Point) (hp : p ∈ halfSpace)
    (E : Value)
    (hz : (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p) E = 0) :
    E = 0 := by
  have hw : weight nu (p 3) ≠ 0 := ne_of_gt
    (Real.rpow_pos_of_pos (div_pos hp (by linarith [show 0 < p 3 from hp])) nu)
  have ho : outputMap (jacobian (alignment d s) p) E = 0 :=
    (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hw)
  have he := outputMap_leftInverse _ _ (alignment_jacobian_inverse_right d s hg p) E
  rw [ho,map_zero] at he
  exact he.symm

/-- All eight physical rows vanish almost everywhere when their genuine
weighted aligned output vanishes. The output may be rough and no
measurability, field equation, inverse operator, or regularity is assumed. -/
theorem weighted_output_zero_ae (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (W : Output)
    (hz : ∀ᵐ p ∂halfSpaceMeasure,
      (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p) (W (alignment d s p)) = 0) :
    ∀ᵐ q ∂halfSpaceMeasure, W q = 0 := by
  have halign : ∀ᵐ p ∂halfSpaceMeasure, W (alignment d s p) = 0 := by
    filter_upwards [hz,ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet]
      with p hzero hp
    exact weighted_output_zero_at d s hg nu p hp _ hzero
  have hphysical := (inverse_alignment_nonsingular d s hg).ae halign
  filter_upwards [hphysical] with q hq
  have hr : alignment d s (Function.invFun (alignment d s) q) = q :=
    Function.rightInverse_invFun hg.2.1.surjective q
  rwa [hr] at hq

/-- Conversely, pulling back an a.e. zero rough output produces zero.
Together these directions certify the transport's exact zero set. -/
theorem weighted_output_zero_ae_iff (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (W : Output) :
    (∀ᵐ p ∂halfSpaceMeasure,
      (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p) (W (alignment d s p)) = 0) ↔
      ∀ᵐ q ∂halfSpaceMeasure, W q = 0 := by
  constructor
  · exact weighted_output_zero_ae d s hg nu W
  · intro hz
    filter_upwards [(alignment_nonsingular d s hg).ae hz] with p hp
    rw [hp,map_zero,smul_zero]

/-- The conclusion includes the affine gauge row and all Lie-algebra coordinates. -/
theorem weighted_output_all_rows_zero (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (W : Output)
    (hz : ∀ᵐ p ∂halfSpaceMeasure,
      (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p) (W (alignment d s p)) = 0) :
    ∀ᵐ q ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3, W q r k = 0 := by
  filter_upwards [weighted_output_zero_ae d s hg nu W hz] with q hq
  intro r k
  exact congrFun (congrFun hq r) k

end KWA3OutputZeroTransport
