import A3GaugeJet

/-! Eight-row covariance, with the original affine background gauge retained.
The total nonlinear field and its gauge background are separate explicit inputs;
actual source matching below supplies their precise relation. -/
noncomputable section
namespace KWA3GaugeRows
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3GaugeJet
open KWTargetPerturbation KWAlignedAugmentedSource
open KWStaticKWReconstruction (derivatives)

def fullRows (A P : Fields) (dA dP : Jets) (B H a b : Fields) (da : Jets) : Value :=
  ![kwRow A P dA dP 0 1,kwRow A P dA dP 0 2,kwRow A P dA dP 0 3,
    kwRow A P dA dP 1 2,kwRow A P dA dP 1 3,kwRow A P dA dP 2 3,
    codivergence A P dP,gaugeS B H a b da]

/-- Literal actual augmentedSource, including derivative of the total fields
and gauge relative to the original background B. No jet realization is assumed. -/
theorem actual_source_match (B v : Correction) (p : Point) :
    augmentedSource B v p = fullRows ((B+v).1 p) ((B+v).2 p)
      (derivatives (B+v).1 p) (derivatives (B+v).2 p)
      (B.1 p) (B.2 p) (v.1 p) (v.2 p) (derivatives v.1 p) := by
  ext r k
  fin_cases r <;> rfl

variable (L : Vec →ₗ[ℝ] Vec)
variable (hL : ∀ v w : Vec, bracket (L v) (L w)=L (bracket v w))
include hL

/-- All seven nonlinear rows and the affine background gauge transform
by one and the same Lie automorphism. The two connection jets use the same k. -/
theorem full_rows_covariance (k A P B H a b : Fields) (dA dP da dk : Jets)
    (hMC : ∀ i j, dk i j-dk j i=bracket (k i) (k j)) :
    fullRows (gaugeConnection L k A) (mappedFields L P)
      (KWA3GaugeJet.connectionJets L k A dA dk) (homogeneousJets L k P dP)
      (gaugeConnection L k B) (mappedFields L H) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k a da) =
        fun r => L (fullRows A P dA dP B H a b da r) := by
  ext r
  fin_cases r <;>
    simp only [fullRows,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
      kw_jet L hL k A P dA dP dk hMC,codivergence_jet L hL,affine_gauge_jet L hL] <;> rfl

private theorem linearC_jet (k A P a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k a da) i j = L (linearC A P a b da i j) := by
  simp only [linearC,covariant_jet L hL,mappedFields,hL,map_sub]

private theorem linearB_jet (k A P a b : Fields) (db : Jets) (i j : Fin 4) :
    linearB (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k b db) i j = L (linearB A P a b db i j) := by
  simp only [linearB,covariant_jet L hL,mappedFields,hL,map_sub,map_add]

private theorem linearQ_jet (k A P a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k a da) (homogeneousJets L k b db) i j = L (linearQ A P a b da db i j) := by
  rw [linearQ,linearC_jet L hL]
  have he : linearB (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k b db) = fun i j => L (linearB A P a b db i j) := by
    funext i j; exact linearB_jet L hL k A P a b db i j
  rw [he,hodge_map]
  simp only [linearQ,map_add]

private theorem linearG_jet (k A P a b : Fields) (db : Jets) :
    linearG (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k b db) = L (linearG A P a b db) := by
  simp only [linearG,covariant_jet L hL,mappedFields,hL,map_add,map_neg]

/-- Linearized eight-row covariance needs only first gauge jets, not MC. -/
theorem linear_rows_covariance (k A P a b : Fields) (da db : Jets) :
    orderedRows (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k a da) (homogeneousJets L k b db) =
        fun r => L (orderedRows A P a b da db r) := by
  ext r
  fin_cases r <;>
    simp only [orderedRows,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
      linearQ_jet L hL,linearG_jet L hL,affine_gauge_jet L hL] <;> rfl

end KWA3GaugeRows

