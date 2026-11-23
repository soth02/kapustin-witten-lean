import SU2Coordinates
import StaticKWAlgebra

/-! Constant conjugation of all linearized Cartesian rows, including gauge.
Derivative slots are supplied arrays. No function-space or source-domain match is asserted. -/
set_option maxHeartbeats 0
noncomputable section
namespace KWOperatorConjugation
open KWStaticKWAlgebra

def conjugate (v : Vec) : Vec := ![-v 0, -v 1, v 2]
def U : KWSU2Coordinates.Mat := ![![0,Complex.I],![Complex.I,0]]
def fields (A : Fields) : Fields := fun i => conjugate (A i)
def jets (dA : Jets) : Jets := fun i j => conjugate (dA i j)

theorem conjugate_involution (v : Vec) : conjugate (conjugate v) = v := by
  ext k; fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail, conjugate]

theorem matrix_conjugation (v : Vec) :
    KWSU2Coordinates.matrix (conjugate v) =
      U * KWSU2Coordinates.matrix v * U.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, conjugate, KWSU2Coordinates.matrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem conjugate_bracket (v w : Vec) :
    bracket (conjugate v) (conjugate w) = conjugate (bracket v w) := by
  ext k; fin_cases k <;> simp [conjugate, bracket] <;> ring

/-- Covariant derivative coefficient, with derivative direction first. -/
def cov (A a : Fields) (da : Jets) (i j : Fin 4) : Vec :=
  da i j + bracket (A i) (a j)
def linearC (A P a b : Fields) (da : Jets) (i j : Fin 4) : Vec :=
  cov A a da i j - cov A a da j i - bracket (b i) (P j) - bracket (P i) (b j)
def linearB (A P a b : Fields) (db : Jets) (i j : Fin 4) : Vec :=
  cov A b db i j - cov A b db j i + bracket (a i) (P j) - bracket (a j) (P i)
def linearQ (A P a b : Fields) (da db : Jets) (i j : Fin 4) : Vec :=
  linearC A P a b da i j + hodge (linearB A P a b db) i j
def linearG (A P a b : Fields) (db : Jets) : Vec :=
  -(cov A b db 0 0 + bracket (a 0) (P 0) +
    (cov A b db 1 1 + bracket (a 1) (P 1)) +
    (cov A b db 2 2 + bracket (a 2) (P 2)) +
    (cov A b db 3 3 + bracket (a 3) (P 3)))
def gaugeS (A P a b : Fields) (da : Jets) : Vec :=
  cov A a da 0 0 + bracket (P 0) (b 0) +
    (cov A a da 1 1 + bracket (P 1) (b 1)) +
    (cov A a da 2 2 + bracket (P 2) (b 2)) +
    (cov A a da 3 3 + bracket (P 3) (b 3))

private theorem cadd (v w : Vec) : conjugate (v+w)=conjugate v+conjugate w := by
  ext k; fin_cases k <;> simp [conjugate] <;> ring
private theorem csub (v w : Vec) : conjugate (v-w)=conjugate v-conjugate w := by
  ext k; fin_cases k <;> simp [conjugate] <;> ring
private theorem cneg (v : Vec) : conjugate (-v) = -conjugate v := by
  ext k; fin_cases k <;> simp [conjugate]
private theorem ccov (A a : Fields) (da : Jets) (i j : Fin 4) :
    cov (fields A) (fields a) (jets da) i j = conjugate (cov A a da i j) := by
  simp only [cov, fields, jets, conjugate_bracket, cadd]
private theorem cC (A P a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC (fields A) (fields P) (fields a) (fields b) (jets da) i j =
      conjugate (linearC A P a b da i j) := by
  simp only [linearC, ccov, fields, conjugate_bracket, csub]
private theorem cB (A P a b : Fields) (db : Jets) (i j : Fin 4) :
    linearB (fields A) (fields P) (fields a) (fields b) (jets db) i j =
      conjugate (linearB A P a b db i j) := by
  simp only [linearB, ccov, fields, conjugate_bracket, csub, cadd]
private theorem chodge (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun k l => conjugate (B k l)) i j = conjugate (hodge B i j) := by
  fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp [hodge, cneg, conjugate]

theorem linearQ_conjugation (A P a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ (fields A) (fields P) (fields a) (fields b) (jets da) (jets db) i j =
      conjugate (linearQ A P a b da db i j) := by
  have hb : linearB (fields A) (fields P) (fields a) (fields b) (jets db) =
      fun k l => conjugate (linearB A P a b db k l) := by
    funext k l; exact cB A P a b db k l
  simp only [linearQ, cC, hb, chodge, cadd]

theorem linearG_conjugation (A P a b : Fields) (db : Jets) :
    linearG (fields A) (fields P) (fields a) (fields b) (jets db) =
      conjugate (linearG A P a b db) := by
  simp only [linearG, ccov, fields, conjugate_bracket, cneg, cadd]

theorem gaugeS_conjugation (A P a b : Fields) (da : Jets) :
    gaugeS (fields A) (fields P) (fields a) (fields b) (jets da) =
      conjugate (gaugeS A P a b da) := by
  simp only [gaugeS, ccov, fields, conjugate_bracket, cadd]

/-- The plus-bracket invariant gauge differs from the coherent negative S row. -/
def printedGauge (A P a b : Fields) (da : Jets) : Vec :=
  -(cov A a da 0 0 + cov A a da 1 1 + cov A a da 2 2 + cov A a da 3 3) +
    (bracket (P 0) (b 0) + bracket (P 1) (b 1) +
      bracket (P 2) (b 2) + bracket (P 3) (b 3))

theorem gauge_sign_defect (A P a b : Fields) (da : Jets) :
    printedGauge A P a b da = -gaugeS A P a b da +
      (2 : ℝ) • (bracket (P 0) (b 0) + bracket (P 1) (b 1) +
        bracket (P 2) (b 2) + bracket (P 3) (b 3)) := by
  ext k; simp [Matrix.vecHead, Matrix.vecTail, printedGauge, gaugeS]; ring

/-- Exact polynomial expansion of the existing unrestricted KW row.
This identifies the linear coefficient without assuming a linearization formula. -/
private theorem bswap (v w : Vec) : bracket v w = -bracket w v := by
  ext k; fin_cases k <;> simp [bracket] <;> ring
private theorem bexp (v w a b : Vec) (e : ℝ) :
    bracket (v+e • a) (w+e • b) = bracket v w +
      e • (bracket v b+bracket a w) + (e*e) • bracket a b := by
  ext k; fin_cases k <;> simp [bracket] <;> ring
private theorem hlin (B C D : Fin 4 → Fin 4 → Vec) (e : ℝ) (i j : Fin 4) :
    hodge (fun k l => B k l+e • C k l+(e*e) • D k l) i j =
    hodge B i j+e • hodge C i j+(e*e) • hodge D i j := by
  fin_cases i <;> fin_cases j <;> ext k <;> simp [hodge] <;> ring
private theorem cexp (A a : Fields) (dA da : Jets) (e : ℝ) (i j : Fin 4) :
    curvature (A+e • a) (dA+e • da) i j = curvature A dA i j +
      e • (cov A a da i j-cov A a da j i)+(e*e) • curvature a 0 i j := by
  simp only [curvature, cov, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
  rw [bexp, bswap (a i) (A j)]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul]
  ring
private theorem eexp (A P a b : Fields) (dP db : Jets) (e : ℝ) (i j : Fin 4) :
    exterior (A+e • a) (P+e • b) (dP+e • db) i j =
    exterior A P dP i j+e • linearB A P a b db i j+(e*e) • exterior a b 0 i j := by
  simp only [exterior, linearB, cov, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
  rw [bexp, bexp]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

theorem kwRow_expansion (A P a b : Fields) (dA dP da db : Jets)
    (e : ℝ) (i j : Fin 4) :
    kwRow (A+e • a) (P+e • b) (dA+e • da) (dP+e • db) i j =
      kwRow A P dA dP i j + e • linearQ A P a b da db i j +
      (e*e) • kwRow a b 0 0 i j := by
  have he : exterior (A+e • a) (P+e • b) (dP+e • db) =
      fun k l => exterior A P dP k l+e • linearB A P a b db k l+(e*e) • exterior a b 0 k l := by
    funext k l
    exact eexp A P a b dP db e k l
  simp only [kwRow, Pi.add_apply, Pi.smul_apply]
  rw [cexp, bexp, he, hlin]
  ext k
  simp only [linearQ, linearC, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem codivergence_expansion (A P a b : Fields) (dP db : Jets) (e : ℝ) :
    codivergence (A+e • a) (P+e • b) (dP+e • db) =
      codivergence A P dP + e • linearG A P a b db +
      (e*e) • codivergence a b 0 := by
  simp only [codivergence, linearG, cov, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
  rw [bexp, bexp, bexp, bexp]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
  ring

end KWOperatorConjugation
