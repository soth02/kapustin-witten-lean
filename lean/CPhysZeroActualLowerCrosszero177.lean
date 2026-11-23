import CPhysZeroBasisSparseGenerators177
import CPhysZeroBasisFibreProducts177
import CPhysOutputFrameCommutators134
import CPhysFrame007
import CPhysZeroLowerPotentialClearing173
import CPhysZeroFixedCorrection169Application
import CPhysOutputHermitianSymmetries134
import CPhysHalfAngleChart144
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
noncomputable section
namespace CPhysZeroActualLowerCrosszero177
open CPhysZeroFixedCorrection169Application
open CPhysZeroCurrentDerivativeClearing168

noncomputable def transform (A : Mat24) : Mat24 := basis.transpose * A * basis
def Block (A : Mat24) : Prop := ∀ i j, blockIndex i ≠ blockIndex j → A i j = 0
def Cross (A : Mat24) : Prop := Block (transform A)

theorem gram : basis.transpose * basis = Matrix.diagonal CPhysZeroCertificateBasis163.gammaR :=
  CPhysZeroCertificateBasis163.literal_basis_gram.1
theorem reconstruction : basis * gramInv * basis.transpose = (1 : Mat24) :=
  CPhysZeroCertificateBasis163.literal_basis_gram.2.1

theorem block_diagonal (d : Fin 24 → ℝ) : Block (Matrix.diagonal d) := by
  intro i j hij
  have hn : i ≠ j := fun h => hij (congrArg blockIndex h)
  simp [Matrix.diagonal_apply, hn]
theorem block_mul {A B : Mat24} (hA : Block A) (hB : Block B) : Block (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : blockIndex i = blockIndex k
  · rw [hB k j (fun hkj => hij (hik.trans hkj)), mul_zero]
  · rw [hA i k hik, zero_mul]
theorem block_add {A B : Mat24} (hA : Block A) (hB : Block B) : Block (A+B) := by
  intro i j hij; change A i j + B i j = 0; rw [hA i j hij, hB i j hij, add_zero]
theorem block_sub {A B : Mat24} (hA : Block A) (hB : Block B) : Block (A-B) := by
  intro i j hij; change A i j - B i j = 0; rw [hA i j hij, hB i j hij, sub_self]
theorem block_smul (c : ℝ) {A : Mat24} (hA : Block A) : Block (c • A) := by
  intro i j hij; change c * A i j = 0; rw [hA i j hij, mul_zero]
theorem product_transport (A B : Mat24) :
    transform (A*B) = transform A * gramInv * transform B := by
  unfold transform
  calc
    basis.transpose * (A*B) * basis =
        basis.transpose * A * (basis * gramInv * basis.transpose) * B * basis := by
          rw [reconstruction]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
theorem cross_mul {A B : Mat24} (hA : Cross A) (hB : Cross B) : Cross (A*B) := by
  unfold Cross; rw [product_transport]
  exact block_mul (block_mul hA (block_diagonal _)) hB
theorem cross_add {A B : Mat24} (hA : Cross A) (hB : Cross B) : Cross (A+B) := by
  unfold Cross transform at *
  rw [Matrix.mul_add, Matrix.add_mul]; exact block_add hA hB
theorem cross_sub {A B : Mat24} (hA : Cross A) (hB : Cross B) : Cross (A-B) := by
  unfold Cross transform at *
  rw [Matrix.mul_sub, Matrix.sub_mul]; exact block_sub hA hB
theorem cross_smul (c : ℝ) {A : Mat24} (hA : Cross A) : Cross (c • A) := by
  unfold Cross transform at *
  rw [Matrix.mul_smul, Matrix.smul_mul]; exact block_smul c hA
theorem cross_transpose {A : Mat24} (hA : Cross A) : Cross A.transpose := by
  have he : transform A.transpose = (transform A).transpose := by
    simp only [transform, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  unfold Cross; rw [he]
  intro i j hij; exact hA j i (Ne.symm hij)
theorem cross_one : Cross (1 : Mat24) := by
  unfold Cross transform; rw [Matrix.mul_one, gram]; exact block_diagonal _
theorem cross_X : Cross X := CPhysZeroBasisSparseGenerators177.literal_X_crosszero
theorem cross_Tx : Cross Vxy := CPhysZeroBasisSparseGenerators177.literal_Tx_crosszero
theorem cross_Tt : Cross VT := CPhysZeroBasisSparseGenerators177.literal_Tt_crosszero
theorem cross_YG : Cross (Y*G) := CPhysZeroBasisFibreProducts177.literal_YG_crosszero
theorem cross_YL : Cross (Y*L) := CPhysZeroBasisFibreProducts177.literal_YL_crosszero

theorem cross_YF (t : ℝ) : Cross (Y * Ff t) := by
  unfold Ff
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
  exact cross_sub (cross_smul _ cross_YG) (cross_smul _ cross_YL)
theorem cross_T (t : ℝ) : Cross (Tf t) :=
  cross_add (cross_smul _ cross_Tx) (cross_smul _ cross_Tt)

theorem W_expansion (t : ℝ) : X * numerator t =
    (2*t) • ((2*t) • (X * (Y * Ff t)) + beta t • (Y * Ff t)) +
    (3*beta t) • ((2*t) • (X * Tf t) + beta t • Tf t) -
    (t*beta t*kap t) • X := by
  have hXXY : X * (X * Y) = -Y := by
    rw [← Matrix.mul_assoc, CPhysOutputFrameCommutators134.X_square,
      Matrix.neg_mul, Matrix.one_mul]
  have hXP : X * Pf t = (2*t) • (X*Y) + beta t • Y := by
    simp only [Pf, Matrix.mul_sub, Matrix.mul_smul, hXXY, smul_neg, sub_neg_eq_add]
  have hXJ : X * Jf t = (2*t) • X + beta t • (1 : Mat24) := by
    simp only [Jf, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      CPhysOutputFrameCommutators134.X_square, smul_neg, sub_neg_eq_add]
  simp only [numerator, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc X (Pf t), ← Matrix.mul_assoc X (Jf t), hXP, hXJ,
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem cross_W (t : ℝ) : Cross (X * numerator t) := by
  rw [W_expansion]
  exact cross_sub
    (cross_add
      (cross_smul _ (cross_add (cross_smul _ (cross_mul cross_X (cross_YF t)))
        (cross_smul _ (cross_YF t))))
      (cross_smul _ (cross_add (cross_smul _ (cross_mul cross_X (cross_T t)))
        (cross_smul _ (cross_T t)))))
    (cross_smul _ cross_X)

theorem transform_hasDerivAt (A : ℝ → Mat24) (Ap : Mat24) (t : ℝ)
    (dA : ∀ i j, HasDerivAt (fun u => A u i j) (Ap i j) t) (i j : Fin 24) :
    HasDerivAt (fun u => transform (A u) i j) (transform Ap i j) t := by
  have dL := entry_mul_hasDerivAt (fun _ => basis.transpose) A 0 Ap t
    (fun a b => hasDerivAt_const t (basis.transpose a b)) dA
  have dR := entry_mul_hasDerivAt (fun u => basis.transpose * A u) (fun _ => basis)
    (basis.transpose * Ap) 0 t (by simpa only [Matrix.zero_mul, zero_add] using dL)
    (fun a b => hasDerivAt_const t (basis a b)) i j
  simpa only [Matrix.mul_zero, add_zero, transform] using dR
theorem cross_Wp (t : ℝ) : Cross (X * numeratorp t) := by
  intro i j hij
  have hd := transform_hasDerivAt (fun u => X * numerator u) (X * numeratorp t) t
    (W_hasDerivAt t) i j
  have he : (fun u => transform (X * numerator u) i j) = fun _ => (0 : ℝ) :=
    funext fun u => cross_W u i j hij
  rw [he] at hd
  exact hd.unique (hasDerivAt_const t 0)
theorem numerator_square (t : ℝ) :
    (numerator t).transpose * numerator t = (X * numerator t).transpose * (X * numerator t) := by
  have hX : X.transpose * X = (1 : Mat24) := by
    rw [CPhysOutputFrameCommutators134.X_skew, Matrix.neg_mul,
      CPhysOutputFrameCommutators134.X_square, neg_neg]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X.transpose, hX, Matrix.one_mul]
theorem cross_Rsquare (t : ℝ) : Cross ((numerator t).transpose * numerator t) := by
  rw [numerator_square]; exact cross_mul (cross_transpose (cross_W t)) (cross_W t)
theorem cross_Gsquare : Cross (G.transpose * G) := by
  have he : (G*G)*basis = basis * Matrix.diagonal CPhysZeroCertificateBasis163.nuR :=
    CPhysZeroCertificateBasis163.literal_basis_gram.2.2
  unfold Cross transform
  rw [KWCPhysFrame007.frame_G_skew, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, he, ← Matrix.mul_assoc, gram]
  simpa only [neg_one_smul] using block_smul (-1 : ℝ)
    (block_mul (block_diagonal CPhysZeroCertificateBasis163.gammaR)
      (block_diagonal CPhysZeroCertificateBasis163.nuR))

theorem cross_Qprime (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Cross (fun a b => deriv (fun u => fixedQ u a b) h) := by
  intro i j hij
  have hf := fixed_family h h0 h1
  have hd := transform_hasDerivAt fixedQ (fixedQprime h) h hf.2.2 i j
  have he : (fun u => transform (fixedQ u) i j) =ᶠ[nhds h] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show h ∈ Set.Ioo (0 : ℝ) 1 from ⟨h0,h1⟩)] with u hu
    have hg := (fixed_family u hu.1 hu.2).2.1
    have hb : polynomialMatrix i j = 0 := by simp only [polynomialMatrix, if_neg hij]
    change transform (fixedQ u) i j = 0
    rw [show transform (fixedQ u) = _ from hg]
    simp only [Matrix.smul_apply, smul_eq_mul, evalMatrix, hb, Polynomial.eval_zero, mul_zero]
  have hz := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const h 0)
  have hder : (fun a b => deriv (fun u => fixedQ u a b) h) = fixedQprime h := by
    funext a b; exact (hf.2.2 a b).deriv
  rw [hder]; exact hz

theorem literal_zero_actual_lower_crosszero
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (i j : Fin 24)
    (hij : CPhysZeroFixedCorrection169Application.blockIndex i ≠
      CPhysZeroFixedCorrection169Application.blockIndex j) :
  let ρ : ℝ := 1 + t ^ 2;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun a b => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) a b) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  let Qp : Mat24 := fun a b => deriv (fun u : ℝ =>
    CPhysZeroFixedCorrection169Application.fixedQ u a b) h;
  (O.transpose * (U - Qp) * O) i j = 0 := by
  intro ρ h O Rh Kp V U Qp
  have hb : 0 < 1-t^2 := by nlinarith
  have hk : 0 < 3*t^4+10*t^2+3 := by positivity
  have hs : (8*t^2*(1-t^2)^2*(3*t^4+10*t^2+3)^2 : ℝ) ≠ 0 := by positivity
  have hc := CPhysZeroLowerPotentialClearing173.literal_zero_lower_potential_half_angle t ht0 ht1
  dsimp only at hc
  have hscaled : Cross ((8*t^2*(1-t^2)^2*(3*t^4+10*t^2+3)^2) • U) := by
    rw [hc]
    exact cross_sub
      (cross_sub
        (cross_sub (cross_smul _ (cross_Rsquare t))
          (cross_smul _ (cross_sub (cross_smul _ (cross_Wp t)) (cross_smul _ (cross_W t)))))
        (cross_smul _ cross_one))
      (cross_smul _ cross_Gsquare)
  have hU : Cross U := by
    intro a b hab
    have hz := hscaled a b hab
    change (transform (_ • U)) a b = 0 at hz
    simp only [transform, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs
  have hh := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  exact cross_sub hU (cross_Qprime h hh.1 hh.2.1) i j hij
end CPhysZeroActualLowerCrosszero177
