import TwoStrandApproximation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A genuine witness for the smooth geometric data class. Both profiles
are nonzero compact smooth bumps; planar cutoffs use the actual squared
Euclidean radius, and the two smooth height cutoffs have distinct bands.
The scalar is deliberately zero: this certifies ValidData, not ScalarData,
a scalar solution, nonzero-amplitude ValidGeometry, or KW existence. -/
noncomputable section
namespace KWTargetAdmissibleDataFixture
open KWTargetApproximation
open scoped ContDiff

def profileBump : ContDiffBump (0 : ℝ) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def root (j : Fin 2) : ℝ := if j=0 then 4 else -4

/-- This is the Euclidean squared radius, not the norm of the product type. -/
def planarRadiusSquared (j : Fin 2) (z : ℝ × ℝ) : ℝ :=
  (z.1-root j)^2+z.2^2

def planar (j : Fin 2) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((1/4-planarRadiusSquared j z)/(3/16))

def step (h y : ℝ) : ℝ := 1-Real.smoothTransition (y-h)

def data : Data where
  a := 4
  profile := fun _ => profileBump
  planarCutoff := planar
  r1 := 1/4
  r2 := 1/2
  Y := 1
  interpolation := step 1
  heightCutoff := step 3
  scalar := fun _ => 0

private theorem planar_smooth (j : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (planar j) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (((contDiff_fst.sub contDiff_const).pow 2).add
      (contDiff_snd.pow 2))).div_const (3/16))

private theorem step_smooth (h : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (step h) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem planar_plateau (j : Fin 2) (z : ℝ × ℝ)
    (hz : planarRadiusSquared j z ≤ (1/4 : ℝ)^2) : planar j z=1 := by
  apply Real.smoothTransition.one_of_one_le
  norm_num at hz ⊢
  linarith

theorem planar_vanishes (j : Fin 2) (z : ℝ × ℝ)
    (hz : (1/2 : ℝ)^2 ≤ planarRadiusSquared j z) : planar j z=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  norm_num at hz ⊢
  linarith

private theorem step_properties (h y : ℝ) :
    0 ≤ step h y ∧ step h y ≤ 1 ∧
    (y ≤ h → step h y=1) ∧ (h+1 ≤ y → step h y=0) := by
  have hlo := Real.smoothTransition.nonneg (y-h)
  have hhi := Real.smoothTransition.le_one (y-h)
  refine ⟨by dsimp [step]; linarith, by dsimp [step]; linarith, ?_, ?_⟩
  · intro hy
    rw [step, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · intro hy
    rw [step, Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

theorem valid_data : ValidData data := by
  refine ⟨by norm_num [data], by norm_num [data], by norm_num [data],
    by norm_num [data], by norm_num [data], ?_, ?_,
    step_smooth 1, step_smooth 3, ?_, ?_⟩
  · intro j
    exact ⟨profileBump.contDiff, profileBump.hasCompactSupport⟩
  · intro j
    refine ⟨planar_smooth j, ?_⟩
    intro z
    refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, ?_, ?_⟩
    · exact planar_plateau j z
    · exact planar_vanishes j z
  · intro y
    norm_num only [data, mul_one] at ⊢
    simpa only [show (1 : ℝ)+1=2 by norm_num] using step_properties 1 y
  · intro y
    norm_num only [data, mul_one] at ⊢
    simpa only [show (3 : ℝ)+1=4 by norm_num] using step_properties 3 y

/-- Both supplied profiles are genuinely nonzero, not analytic zero bumps. -/
theorem profiles_nonzero (j : Fin 2) : data.profile j 0=1 := by
  apply profileBump.one_of_mem_closedBall
  norm_num [profileBump, Metric.mem_closedBall]

theorem height_bands_distinct : data.interpolation 2=0 ∧ data.heightCutoff 2=1 := by
  constructor
  · simpa only [data] using (step_properties 1 2).2.2.2 (by norm_num)
  · simpa only [data] using (step_properties 3 2).2.2.1 (by norm_num)

theorem zero_geometry : ValidGeometry data 0 := ValidGeometry_zero data

end KWTargetAdmissibleDataFixture
