import OperatorConjugation
import Mathlib.Tactic.NormNum

/-! The full principal symbol in the existing row convention.
Eight real component slots act identically on each of the three Lie components.
This finite certificate makes no domain, coercivity, or spectral assertion. -/
set_option maxHeartbeats 0
noncomputable section
namespace KWPrincipalSymbol
open KWStaticKWAlgebra KWOperatorConjugation

def symbolInt : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![![![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,-1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,-1,0,0,0],![1,0,0,0,0,0,0,0]],![![-1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,1,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,-1,0,0,0],![0,0,0,0,0,-1,0,0],![0,1,0,0,0,0,0,0]],![![0,0,0,0,0,0,0,1],![-1,0,0,0,0,0,0,0],![0,0,0,0,0,-1,0,0],![0,-1,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,-1,0],![0,0,1,0,0,0,0,0]],![![0,0,0,0,0,0,-1,0],![0,0,0,0,0,1,0,0],![-1,0,0,0,0,0,0,0],![0,0,0,0,-1,0,0,0],![0,-1,0,0,0,0,0,0],![0,0,-1,0,0,0,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,1,0,0,0,0]]]

def symbol (axis : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  (symbolInt axis).map (fun z => (z : ℝ))

private theorem integer_clifford : ∀ i j : Fin 4,
    (symbolInt i).transpose * symbolInt j + (symbolInt j).transpose * symbolInt i =
      if i=j then (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  decide +kernel

theorem transpose_clifford (i j : Fin 4) :
    (symbol i).transpose * symbol j + (symbol j).transpose * symbol i =
      if i=j then (2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0 := by
  ext r c
  have hz := congrFun (congrFun (integer_clifford i j) r) c
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hz ⊢
  simp only [symbol, Matrix.map_apply]
  split_ifs at hz ⊢ <;> simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hz ⊢ <;> norm_cast at hz ⊢



/-- Existing full rows, ordered q01,q02,q03,q12,q13,q23,g,S. -/
def orderedRows (A P a b : Fields) (da db : Jets) : Fin 8 → Vec :=
  ![linearQ A P a b da db 0 1, linearQ A P a b da db 0 2,
    linearQ A P a b da db 0 3, linearQ A P a b da db 1 2,
    linearQ A P a b da db 1 3, linearQ A P a b da db 2 3,
    linearG A P a b db, gaugeS A P a b da]

def connectionJets (axis : Fin 4) (v : Fin 8 → Vec) : Jets :=
  fun i j => if i=axis then v (Fin.castAdd 4 j) else 0

def higgsJets (axis : Fin 4) (v : Fin 8 → Vec) : Jets :=
  fun i j => if i=axis then v (Fin.natAdd 4 j) else 0

private theorem bz (v : Vec) : bracket 0 v = 0 := by
  ext k; fin_cases k <;> simp [bracket]
private theorem b0 (v : Vec) : bracket v 0 = 0 := by
  ext k; fin_cases k <;> simp [bracket]

/-- Matrix action agrees with the derivative-only part of the existing full rows,
for arbitrary coefficients in all eight slots and all three Lie components. -/
theorem symbol_matches_rows (axis : Fin 4) (v : Fin 8 → Vec) (r : Fin 8) (k : Fin 3) :
    (∑ c : Fin 8, symbol axis r c * v c k) =
      orderedRows 0 0 0 0 (connectionJets axis v) (higgsJets axis v) r k := by
  fin_cases axis <;> fin_cases r <;>
    simp [symbol, symbolInt, Matrix.map_apply, Fin.sum_univ_succ,
      orderedRows, connectionJets, higgsJets, linearQ, linearC, linearB, cov,
      linearG, gaugeS, hodge, bz, b0]

/-- The derivative-only part is independent of every background and field value. -/
theorem rows_derivative_split (A P a b : Fields) (da db : Jets) :
    orderedRows A P a b da db =
      orderedRows A P a b 0 0 + orderedRows 0 0 0 0 da db := by
  ext r k
  fin_cases r <;>
    simp [orderedRows, linearQ, linearC, linearB, cov, linearG, gaugeS, hodge, bz, b0] <;> ring

end KWPrincipalSymbol

#print axioms KWPrincipalSymbol.transpose_clifford
#print axioms KWPrincipalSymbol.symbol_matches_rows
#print axioms KWPrincipalSymbol.rows_derivative_split
