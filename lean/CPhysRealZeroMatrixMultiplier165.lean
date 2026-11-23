import CPhysLiteralOutputSquare140
import CPhysRealZeroDomainInclusion107
import CPhysDomainInteriorSmooth106
import CPhysLiteralCurrentDerivative140
import CPhysRealZeroLiteralDensity159
import CPhysZeroCoupledBlockExpansion578
set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRealZeroMatrixMultiplier165
open KWCPhys363
theorem actual_real_zero_matrix_multiplier_identity
    (g : P0) (hg : D0r g) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (Qcorr : ℝ → Mat24) (Qp : Mat24)
    (hQ : ∀ i j : Fin 24, HasDerivAt (fun t => Qcorr t i j) (Qp i j) h)
    (hsym : (Qcorr h).transpose = Qcorr h) :
    let ε : ℝ := 1 / 100;
    let f : P := realInclusion g;
    let r : ℝ → R24 := fun t i => (extend f t i).re;
    let d : R24 := fun i => (heightDeriv f h i).re;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t =>
      B t * (G + (a t) • L) + (M t).transpose * V0 t - (1 / 2 : ℝ) • 1;
    let K : ℝ → Mat24 := fun t => (s t) • (X * R t);
    let Kp : Mat24 := fun i j => deriv (fun t => K t i j) h;
    let V : Mat24 := (1 / 4 + 1 / h ^ 2 : ℝ) • (1 : Mat24) +
      (p h)⁻¹ • (G.transpose * G);
    let U : Mat24 := (R h).transpose * R h - Kp - ε • V - Qp;
    let E : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      Fin.addCases
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (((1 - ε) * p h) • (1 : Mat24)) ri q)
          (fun q : Fin 24 => -(Qcorr h ri q)) j)
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => -(Qcorr h ri q))
          (fun q : Fin 24 => U ri q) j) i;
    let jet : Fin (24 + 24) → ℝ := Fin.addCases
      (fun i => d i) (fun i => r h i);
    let J : ℝ → ℝ := fun t =>
      ∑ i : Fin 24, r t i * ((K t + Qcorr t).mulVec (r t)) i;
    square (Tn 0 f h - (1 / 2 : ℂ) • extend f h) -
        ε * AnDensity 0 f h - deriv J h =
      ∑ i : Fin (24 + 24), jet i * (E.mulVec jet) i := by
  open CPhysRealZeroMultiplierAlgebra159 CPhysRealZeroLiteralDensity159 in
  let r := profile g
  let d := velocity g h
  let V : Mat24 := (1 / 4 + 1 / h ^ 2 : ℝ) • 1 + (p h)⁻¹ • (G.transpose * G)
  let U : Mat24 := (realR h).transpose * realR h - realKp h - (1 / 100 : ℝ) • V - Qp
  have hr : ∀ i, HasDerivAt (fun t => r t i) (d i) h :=
    fun i => profile_derivative g hg h hh0 hh1 i
  have hK := correction_current r d realK (realKp h) h hr
    (fun i j => (realK_entry h hh0 hh1 i j).hasDerivAt)
    (realK_symmetric h hh0 hh1)
  have hQc := correction_current r d Qcorr Qp h hr hQ hsym
  have hJ : HasDerivAt (fun t => quad (realK t + Qcorr t) (r t) (r t))
      ((2 * quad (realK h) d (r h) + quad (realKp h) (r h) (r h)) +
        (2 * quad (Qcorr h) d (r h) + quad Qp (r h) (r h))) h := by
    have heq : (fun t => quad (realK t + Qcorr t) (r t) (r t)) =
        (fun t => quad (realK t) (r t) (r t) + quad (Qcorr t) (r t) (r t)) :=
      funext (fun t => quad_add _ _ _ _)
    rw [heq]
    exact hK.add hQc
  have hexp := CPhysZeroCoupledBlockExpansion578.coupled_symmetric_expand
    ((1 - (1 / 100 : ℝ)) * p h) (Qcorr h) U hsym d (r h)
  change square (Tn 0 (realInclusion g) h - (1 / 2 : ℂ) • extend (realInclusion g) h) -
      (1 / 100 : ℝ) * AnDensity 0 (realInclusion g) h -
      deriv (fun t => quad (realK t + Qcorr t) (r t) (r t)) h =
    ∑ i : Fin (24 + 24), CPhysZeroCoupledBlockExpansion578.joined d (r h) i *
      (CPhysZeroCoupledBlockExpansion578.coupled
        (((1 - (1 / 100 : ℝ)) * p h) • 1) (Qcorr h) U *ᵥ
        CPhysZeroCoupledBlockExpansion578.joined d (r h)) i
  have hquad : ∀ A u v, CPhysZeroCoupledBlockExpansion578.quad A u v = quad A u v :=
    fun _ _ _ => rfl
  simp only [hquad] at hexp
  rw [actual_real_zero_square g hg h hh0 hh1,
    actual_real_zero_input_density g hg h hh0 hh1, hJ.deriv, hexp]
  change p h * (d ⬝ᵥ d) + quad ((realR h).transpose * realR h - realKp h) (r h) (r h) +
      deriv (fun t => quad (realK t) (r t) (r t)) h -
      (1 / 100 : ℝ) * (p h * (d ⬝ᵥ d) + quad V (r h) (r h)) -
      ((2 * quad (realK h) d (r h) + quad (realKp h) (r h) (r h)) +
        (2 * quad (Qcorr h) d (r h) + quad Qp (r h) (r h))) =
    (1 - (1 / 100 : ℝ)) * p h * (d ⬝ᵥ d) -
      2 * quad (Qcorr h) d (r h) + quad U (r h) (r h)
  rw [hK.deriv]
  simp only [U, quad_sub, quad_smul]
  ring
end CPhysRealZeroMatrixMultiplier165
