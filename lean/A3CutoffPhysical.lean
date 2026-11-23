import A3StaticCommutator
import A2ResidualDecomposition
import A1BackgroundInteraction

/-! Actual cutoff equation for an arbitrary physical background. The finite
product rule and Clifford symbol are reused from063; no new convention or
model-dependent commutator is introduced. -/
noncomputable section
namespace KWA3CutoffPhysical
open KWTargetPerturbation KWTargetApproximation KWRegularityImports
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWAlignedAugmentedSource
open KWStaticKWReconstruction (derivatives)
open KWA1Operator KWA3StaticCommutator KWA1BackgroundInteraction
open KWA3TransverseSymmetry
open KWA2ResidualDecomposition KWA2AlignedQuadratic KWQuadraticEnergy
open scoped ContDiff

/-- Smoothness only on the actual half-space is sufficient. -/
theorem scalarMultiply_smooth (c : Point → ℝ) (v : Correction)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c halfSpace) (hv : SmoothCorrection v) :
    SmoothCorrection (scalarMultiply c v) := by
  exact (hc.smul hv.fst).prodMk (hc.smul hv.snd)

/-- The actual derivative product rule for all eight physical rows, including
the positive affine gauge row. No background regularity is needed. -/
theorem physical_product_rule (B v : Correction) (c : Point → ℝ) (p : Point)
    (hc : DifferentiableAt ℝ c p)
    (hv : DifferentiableAt ℝ (correctionValue v) p) :
    physicalLinear B (scalarMultiply c v) p = c p • physicalLinear B v p +
      commutator (cutoffGradient c p) (v.1 p) (v.2 p) := by
  obtain ⟨ha,hb⟩ := derivatives_scalarMultiply c v p hc hv
  change orderedRows (B.1 p) (B.2 p)
    ((scalarMultiply c v).1 p) ((scalarMultiply c v).2 p)
    (derivatives (scalarMultiply c v).1 p) (derivatives (scalarMultiply c v).2 p) = _
  rw [ha,hb]
  exact rows_scalar_product _ _ _ _ _ _ _ _

/-- The commutator is literally the certified principal symbol evaluated on
the actual derivative of the scalar cutoff and the actual correction values. -/
theorem physical_product_symbol (B v : Correction) (c : Point → ℝ) (p : Point)
    (hc : DifferentiableAt ℝ c p)
    (hv : DifferentiableAt ℝ (correctionValue v) p) :
    physicalLinear B (scalarMultiply c v) p = c p • physicalLinear B v p +
      ∑ i : Fin 4, cutoffGradient c p i • matrixAction (symbol i) (fieldValue (v.1 p) (v.2 p)) := by
  rw [physical_product_rule B v c p hc hv,commutator_symbol]

theorem physical_product_on_halfSpace (B v : Correction) (c : Point → ℝ)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c halfSpace) (hv : SmoothCorrection v)
    (p : Point) (hp : p ∈ halfSpace) :
    physicalLinear B (scalarMultiply c v) p = c p • physicalLinear B v p +
      ∑ i : Fin 4, cutoffGradient c p i • matrixAction (symbol i) (fieldValue (v.1 p) (v.2 p)) := by
  have ho : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  exact physical_product_symbol B v c p
    (((hc p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp))
    (((hv p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp))

/-- Exact localized normal form against any reference background R. The
background difference is R-B, and the original nonlinear source and quadratic
term enter with minus signs. No estimate or localized equation is assumed. -/
theorem localized_normal_form (B R v : Correction) (c : Point → ℝ) (p : Point)
    (hc : DifferentiableAt ℝ c p)
    (hB : DifferentiableAt ℝ (correctionValue B) p)
    (hv : DifferentiableAt ℝ (correctionValue v) p) :
    physicalLinear R (scalarMultiply c v) p =
      c p • (augmentedSource B v p - augmentedSource B 0 p - quadraticOutput v p +
        boundedInteraction (correctionValue (R-B) p) (correctionValue v p)) +
      commutator (cutoffGradient c p) (v.1 p) (v.2 p) := by
  rw [physical_product_rule R v c p hc hv]
  have hd := actual_background_difference R B v p
  have he := physical_decomposition B v p hB.fst hB.snd hv.fst hv.snd
  have hr : physicalLinear R v p = augmentedSource B v p - augmentedSource B 0 p -
      quadraticOutput v p + boundedInteraction (correctionValue (R-B) p) (correctionValue v p) := by
    rw [←hd,he]
    abel
  rw [hr]

/-- Localized equation of an actual solved correction. This is the algebraic
entry for an ordinary left parametrix; it asserts no parametrix estimate. -/
theorem localized_solved_equation (B R v : Correction) (c : Point → ℝ) (p : Point)
    (hc : DifferentiableAt ℝ c p)
    (hB : DifferentiableAt ℝ (correctionValue B) p)
    (hv : DifferentiableAt ℝ (correctionValue v) p)
    (hsolve : augmentedSource B v p = 0) :
    physicalLinear R (scalarMultiply c v) p =
      c p • (-augmentedSource B 0 p - quadraticOutput v p +
        boundedInteraction (correctionValue (R-B) p) (correctionValue v p)) +
      commutator (cutoffGradient c p) (v.1 p) (v.2 p) := by
  simpa only [hsolve,zero_sub] using localized_normal_form B R v c p hc hB hv

/-- The eighth row has zero quadratic term in the literal nonlinear map. -/
theorem quadratic_gauge_zero (v : Correction) (p : Point) :
    quadraticOutput v p 7 = 0 := rfl

/-- The affine gauge commutator is the positive contraction d(c) with the
connection correction. It is not omitted from the localized operator. -/
theorem physical_gauge_product (B v : Correction) (c : Point → ℝ) (p : Point)
    (hc : DifferentiableAt ℝ c p)
    (hv : DifferentiableAt ℝ (correctionValue v) p) :
    gaugeRow B (scalarMultiply c v) p = c p • gaugeRow B v p +
      ∑ i : Fin 4, cutoffGradient c p i • v.1 p i := by
  have he := congrArg (fun z : Value => z 7) (physical_product_rule B v c p hc hv)
  change gaugeRow B (scalarMultiply c v) p = c p • gaugeRow B v p +
    commutator (cutoffGradient c p) (v.1 p) (v.2 p) 7 at he
  rw [he]
  congr 1
  ext k
  fin_cases k <;> simp [commutator,orderedRows,gaugeS,cov,bracket,Fin.sum_univ_succ,
    Matrix.vecHead,Matrix.vecTail,add_assoc]

end KWA3CutoffPhysical
