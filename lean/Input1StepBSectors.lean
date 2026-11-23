import Input1StepAProjection
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 Input1StepAProjection
namespace Input1StepBSectors

abbrev LieCoordinates := Fin 3 → ℂ
abbrev Two := ℂ × ℂ
abbrev Three := ℂ × ℂ × ℂ

def b (v : V) (j : Fin 3) : ℂ := ((v (0,j) : ℂ) + Complex.I * (v (1,j) : ℂ)) / 2
def beta (v : V) (j : Fin 3) : ℂ := ((v (6,j) : ℂ) + Complex.I * (v (3,j) : ℂ)) / 2
def o (v : V) (j : Fin 3) : ℂ := ((v (4,j) : ℂ) - Complex.I * (v (5,j) : ℂ)) / 2

def plus (z : LieCoordinates) : ℂ := (z 0 + Complex.I * z 1) / 2
noncomputable def middle (z : LieCoordinates) : ℂ := z 2
def minus (z : LieCoordinates) : ℂ := (z 0 - Complex.I * z 1) / 2

/-- Columns are σ₁−iσ₂, σ₃, and σ₁+iσ₂ respectively. -/
def fromWeights (a m n : ℂ) : LieCoordinates := ![a+n, Complex.I * (n-a), m]

theorem fromWeights_encode (z : LieCoordinates) : fromWeights (plus z) (middle z) (minus z) = z := by
  funext j
  fin_cases j <;> simp [fromWeights, plus, middle, minus]
  · ring
  · ring_nf
    simp [Complex.I_sq]

def sector1 (v : V) : Two := (plus (b v), plus (beta v))
def sector2 (v : V) : Three := (middle (b v), middle (beta v), plus (o v))
def sector3 (v : V) : Three := (minus (b v), minus (beta v), middle (o v))
def sector4 (v : V) : ℂ := minus (o v)

/-- Reconstruct the original eight real rows in (b₁,b₂,b₃,bₜ,c₁,c₂,c₃,cₜ) order. -/
def decode (kept : V) (s1 : Two) (s2 s3 : Three) (s4 : ℂ) : V :=
  (EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).symm (fun k =>
    let B := fromWeights s1.1 s2.1 s3.1 k.2
    let D := fromWeights s1.2 s2.2.1 s3.2.1 k.2
    let O := fromWeights s2.2.2 s3.2.2 s4 k.2
    ![2 * B.re, 2 * B.im, kept (2,k.2), 2 * D.im, 2 * O.re, -2 * O.im, 2 * D.re, kept (7,k.2)] k.1)

theorem reconstruct (v : V) :
    decode (P27 v) (sector1 v) (sector2 v) (sector3 v) (sector4 v) = v := by
  ext ⟨r,j⟩
  change ![2 * (fromWeights (plus (b v)) (middle (b v)) (minus (b v)) j).re,
    2 * (fromWeights (plus (b v)) (middle (b v)) (minus (b v)) j).im, P27 v (2,j),
    2 * (fromWeights (plus (beta v)) (middle (beta v)) (minus (beta v)) j).im,
    2 * (fromWeights (plus (o v)) (middle (o v)) (minus (o v)) j).re,
    -2 * (fromWeights (plus (o v)) (middle (o v)) (minus (o v)) j).im,
    2 * (fromWeights (plus (beta v)) (middle (beta v)) (minus (beta v)) j).re, P27 v (7,j)] r = _
  simp only [fromWeights_encode, P27_apply, true_or, or_true, if_true]
  fin_cases r <;> norm_num [b,beta,o,Complex.div_re,Complex.div_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> first | rfl | (ring_nf; rfl)

theorem eq_zero_of_sectors (v : V) (hP : P27 v = 0) (h1 : sector1 v = 0)
    (h2 : sector2 v = 0) (h3 : sector3 v = 0) (h4 : sector4 v = 0) : v = 0 := by
  rw [← reconstruct v, hP, h1, h2, h3, h4]
  ext ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> simp [decode, fromWeights]

/-- These are the two real equations returned by the project's Case-4 recovery theorem. -/
theorem sector4_eq_zero_iff (v : V) : sector4 v = 0 ↔
    v (4,0) = v (5,1) ∧ v (4,1) = -v (5,0) := by
  rw [Complex.ext_iff]
  norm_num [sector4, minus, o, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

end Input1StepBSectors

