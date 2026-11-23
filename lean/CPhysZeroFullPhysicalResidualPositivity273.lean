import CPhysZeroFullScaledPhysicalPositivity273
import CPhysZeroCongruenceScalingInverse176
import CPhysHalfAngleChart144
import Zex606
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroFullPhysicalResidualPositivity273

/-- Double-sum quadratic form equals the `x i * (A.mulVec x) i` form (no symmetry used). -/
theorem quad_eq_mulVec_form (A : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (y : Fin (24 + 24) → ℝ) :
    (∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), A i j * y i * y j) =
      ∑ i : Fin (24 + 24), y i * (A.mulVec y) i := by
  show _ = ∑ i : Fin (24 + 24), y i * ∑ j : Fin (24 + 24), A i j * y j
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- Congruence transport: positivity of the scaled congruence `c • (Sᵀ E S)` at `Sinv x`,
with `S * Sinv = 1` and `0 < c`, gives positivity of `E` at `x`. No symmetry of `E`. -/
theorem psd_of_scaled_congruence
    (E S Sinv : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (c : ℝ)
    (hc : 0 < c) (hSS : S * Sinv = 1) (x : Fin (24 + 24) → ℝ)
    (hpsd : 0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
      (c • (S.transpose * E * S)) i j * (Sinv.mulVec x) i * (Sinv.mulVec x) j) :
    0 ≤ ∑ i : Fin (24 + 24), x i * (E.mulVec x) i := by
  rw [quad_eq_mulVec_form] at hpsd
  have hy : S.mulVec (Sinv.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
  have hcs : ∀ i : Fin (24 + 24),
      ((c • (S.transpose * E * S)).mulVec (Sinv.mulVec x)) i =
        c * ((S.transpose * E * S).mulVec (Sinv.mulVec x)) i := by
    intro i
    rw [Matrix.smul_mulVec_assoc]
    rfl
  simp only [hcs] at hpsd
  have hpull : (∑ i : Fin (24 + 24), (Sinv.mulVec x) i *
        (c * ((S.transpose * E * S).mulVec (Sinv.mulVec x)) i)) =
      c * ∑ i : Fin (24 + 24), (Sinv.mulVec x) i *
        ((S.transpose * E * S).mulVec (Sinv.mulVec x)) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcong : (∑ i : Fin (24 + 24), (Sinv.mulVec x) i *
        ((S.transpose * E * S).mulVec (Sinv.mulVec x)) i) =
      ∑ i : Fin (24 + 24), x i * (E.mulVec x) i := by
    show (Sinv.mulVec x) ⬝ᵥ ((S.transpose * E * S).mulVec (Sinv.mulVec x)) =
      x ⬝ᵥ (E.mulVec x)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hy]
  rw [hpull, hcong] at hpsd
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpsd) hc

theorem literal_zero_full_physical_residual_psd :
    let ε : ℝ := 1 / 100;
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u =>
      B u * (G + (a u) • L) + (M u).transpose * V0 u - (1 / 2 : ℝ) • 1;
    let K : ℝ → Mat24 := fun u => (s u) • (X * R u);
    let Kp : ℝ → Mat24 := fun u i j => deriv (fun v => K v i j) u;
    let Qcorr : ℝ → Mat24 := CPhysZeroFixedCorrection169Application.fixedQ;
    let Qp : ℝ → Mat24 := fun u i j => deriv (fun v => Qcorr v i j) u;
    let V : ℝ → Mat24 := fun u =>
      (1 / 4 + 1 / u ^ 2 : ℝ) • (1 : Mat24) + (p u)⁻¹ • (G.transpose * G);
    let U : ℝ → Mat24 := fun u =>
      (R u).transpose * R u - Kp u - ε • V u - Qp u;
    let E : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun u i j =>
      Fin.addCases
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (((1 - ε) * p u) • (1 : Mat24)) ri q)
          (fun q : Fin 24 => -(Qcorr u ri q)) j)
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => -(Qcorr u ri q))
          (fun q : Fin 24 => U u ri q) j) i;
    ∀ u : ℝ, 0 < u → u < 1 → ∀ x : Fin (24 + 24) → ℝ,
      0 ≤ ∑ i : Fin (24 + 24), x i * ((E u).mulVec x) i := by
  intro ε B R K Kp Qcorr Qp V U E u hu0 hu1 x
  -- Step 1: the half-angle chart is onto (0,1): t = u / (1 + s u).
  obtain ⟨t, ht0, ht1, hth⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * t / (1 + t ^ 2) = u :=
    ⟨u / (1 + s u), CPhysHalfAngleChart144.half_angle_inverse u hu0 hu1⟩
  -- Step 2: ZSI's SAME S, Sinv, c at this t (ZSI's block48 is definitionally ZSC's block).
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t)
  let Dinv : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    (if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t)⁻¹)
  let Oinv : Mat24 := CPhysZeroFixedCorrection169Application.gramInv * O.transpose
  let h : ℝ := 2 * t / (1 + t ^ 2)
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D))
  let Sinv : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t) • Oinv) (0 : Mat24) (0 : Mat24) (h⁻¹ • (Dinv * Oinv))
  let c : ℝ := 2 * (1 + t ^ 2) ^ 2 * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2
  have hZSI : S * Sinv = 1 ∧ Sinv * S = 1 ∧ 0 < c :=
    CPhysZeroCongruenceScalingInverse176.literal_zero_congruence_scaling_inverse t ht0 ht1
  obtain ⟨hSS', -, hc'⟩ := hZSI
  -- Step 3: FullZ at t and the vector Sinv x.
  have hZ := CPhysZeroFullScaledPhysicalPositivity273.literal_zero_full_scaled_physical_psd
    t ht0 ht1 (Sinv.mulVec x)
  -- Step 4: identify ZEX's E u with FullZ's coupled block at h = u.
  have hV : ((1 / 4 + 1 / u ^ 2 : ℝ) • (1 : Mat24) + (p u)⁻¹ • (G.transpose * G)) =
      (1 / 4 : ℝ) • (1 : Mat24) + (p u)⁻¹ • (G.transpose * G) +
        (u ^ 2)⁻¹ • (1 : Mat24) := by
    rw [add_smul, one_div (u ^ 2)]
    abel
  have h99 : (1 - ε) * p u = (99 / 100 : ℝ) * p u := by
    show (1 - 1 / 100 : ℝ) * p u = _
    norm_num
  have hE : E u = CPhysZeroCoupledBlockExpansion578.coupled
      (((99 / 100 : ℝ) * p u) • (1 : Mat24))
      (CPhysZeroFixedCorrection169Application.fixedQ u)
      ((R u).transpose * R u - Kp u -
        (1 / 100 : ℝ) • ((1 / 4 : ℝ) • (1 : Mat24) + (p u)⁻¹ • (G.transpose * G) +
          (u ^ 2)⁻¹ • (1 : Mat24)) - Qp u) := by
    calc E u = CPhysZeroCoupledBlockExpansion578.coupled
          (((1 - ε) * p u) • (1 : Mat24))
          (CPhysZeroFixedCorrection169Application.fixedQ u)
          ((R u).transpose * R u - Kp u -
            (1 / 100 : ℝ) • ((1 / 4 + 1 / u ^ 2 : ℝ) • (1 : Mat24) +
              (p u)⁻¹ • (G.transpose * G)) - Qp u) := rfl
      _ = _ := by rw [h99, hV]
  -- Step 5: transport.
  apply psd_of_scaled_congruence (E u) S Sinv c hc' hSS' x
  rw [hE, ← hth]
  exact hZ

end CPhysZeroFullPhysicalResidualPositivity273
