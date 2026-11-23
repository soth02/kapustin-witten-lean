import CPhysZeroEncodedBlock0Matching180
import CPhysZeroBlock0PhysicalLowerTransport195
import CPhysZeroCertificateBlock0600
import CPhysZeroPhysicalScaledCongruence176
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlock0PhysicalPositivity222

/-- The literal `κ` sends the upper half `i` of `Fin 8` to the derivative-jet coordinate `i`. -/
theorem kappa_castAdd (i : Fin 4) :
    (![0, 1, 2, 3, 24, 25, 26, 27] : Fin 8 → Fin (24 + 24)) (Fin.castAdd 4 i) =
      Fin.castAdd 24 (Fin.castLE (by norm_num) i) := by
  fin_cases i <;> rfl

/-- The literal `κ` sends the lower half `4 + i` of `Fin 8` to the value-jet coordinate `24 + i`. -/
theorem kappa_natAdd (i : Fin 4) :
    (![0, 1, 2, 3, 24, 25, 26, 27] : Fin 8 → Fin (24 + 24)) (Fin.natAdd 4 i) =
      Fin.natAdd 24 (Fin.castLE (by norm_num) i) := by
  fin_cases i <;> rfl

theorem block_ul (A B C D : Mat24) (x y : Fin 24) :
    CPhysZeroPhysicalScaledCongruence176.block A B C D
      (Fin.castAdd 24 x) (Fin.castAdd 24 y) = A x y := by
  simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left]

theorem block_ur (A B C D : Mat24) (x y : Fin 24) :
    CPhysZeroPhysicalScaledCongruence176.block A B C D
      (Fin.castAdd 24 x) (Fin.natAdd 24 y) = B x y := by
  simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left, Fin.addCases_right]

theorem block_ll (A B C D : Mat24) (x y : Fin 24) :
    CPhysZeroPhysicalScaledCongruence176.block A B C D
      (Fin.natAdd 24 x) (Fin.castAdd 24 y) = C x y := by
  simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left, Fin.addCases_right]

/-- Upper/upper rectangle: the sixteen accepted children `eA_i_j`, at their source pairing. -/
theorem upper_upper (t : ℝ) (i j : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg0 (Fin.castAdd 4 i).val (Fin.castAdd 4 j).val) t =
      1600 * CPhysZeroEncodedBlock0Matching180.Ahat t (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) j) := by
  fin_cases i <;> fin_cases j
  exacts [CPhysZeroEncodedBlock0Matching180.eA_0_0 t,
    CPhysZeroEncodedBlock0Matching180.eA_0_1 t,
    CPhysZeroEncodedBlock0Matching180.eA_0_2 t,
    CPhysZeroEncodedBlock0Matching180.eA_0_3 t,
    CPhysZeroEncodedBlock0Matching180.eA_1_0 t,
    CPhysZeroEncodedBlock0Matching180.eA_1_1 t,
    CPhysZeroEncodedBlock0Matching180.eA_1_2 t,
    CPhysZeroEncodedBlock0Matching180.eA_1_3 t,
    CPhysZeroEncodedBlock0Matching180.eA_2_0 t,
    CPhysZeroEncodedBlock0Matching180.eA_2_1 t,
    CPhysZeroEncodedBlock0Matching180.eA_2_2 t,
    CPhysZeroEncodedBlock0Matching180.eA_2_3 t,
    CPhysZeroEncodedBlock0Matching180.eA_3_0 t,
    CPhysZeroEncodedBlock0Matching180.eA_3_1 t,
    CPhysZeroEncodedBlock0Matching180.eA_3_2 t,
    CPhysZeroEncodedBlock0Matching180.eA_3_3 t]

/-- Upper/lower rectangle: the sixteen accepted children `eB_i_j`. -/
theorem upper_lower (t : ℝ) (ht1 : t < 1) (i j : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg0 (Fin.castAdd 4 i).val (Fin.natAdd 4 j).val) t =
      1600 * CPhysZeroEncodedBlock0Matching180.Bhat t (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) j) := by
  fin_cases i <;> fin_cases j
  exacts [CPhysZeroEncodedBlock0Matching180.eB_0_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_0_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_0_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_0_3 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_1_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_1_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_1_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_1_3 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_2_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_2_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_2_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_2_3 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_3_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_3_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_3_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eB_3_3 t ht1]

/-- Lower/upper rectangle: the sixteen accepted children `eBt_i_j` (transpose kept ordered). -/
theorem lower_upper (t : ℝ) (ht1 : t < 1) (i j : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg0 (Fin.natAdd 4 i).val (Fin.castAdd 4 j).val) t =
      1600 * (CPhysZeroEncodedBlock0Matching180.Bhat t).transpose (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) j) := by
  fin_cases i <;> fin_cases j
  exacts [CPhysZeroEncodedBlock0Matching180.eBt_0_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_0_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_0_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_0_3 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_1_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_1_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_1_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_1_3 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_2_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_2_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_2_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_2_3 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_3_0 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_3_1 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_3_2 t ht1,
    CPhysZeroEncodedBlock0Matching180.eBt_3_3 t ht1]

theorem exists_castAdd (a : Fin 8) (ha : a.val < 4) : ∃ i : Fin 4, a = Fin.castAdd 4 i :=
  ⟨⟨a.val, ha⟩, Fin.ext rfl⟩

theorem exists_natAdd (a : Fin 8) (ha : 4 ≤ a.val) : ∃ i : Fin 4, a = Fin.natAdd 4 i :=
  ⟨⟨a.val - 4, by omega⟩, Fin.ext (by simp only [Fin.coe_natAdd]; omega)⟩

theorem literal_zero_block_0_physical_psd
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (x : Fin 8 → ℝ) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  let Qp : Mat24 := fun i j => deriv (fun u : ℝ =>
    CPhysZeroFixedCorrection169Application.fixedQ u i j) h;
  let E : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroCoupledBlockExpansion578.coupled
      (((99 / 100 : ℝ) * p h) • (1 : Mat24))
      (CPhysZeroFixedCorrection169Application.fixedQ h) (U - Qp);
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let κ : Fin 8 → Fin (24 + 24) := ![0, 1, 2, 3, 24, 25, 26, 27];
  0 ≤ ∑ a : Fin 8, ∑ b : Fin 8,
    (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  -- ZSC at the same strict chart point: the physical form is block(Ahat, Bhat, Bhatᵀ, Chat).
  obtain ⟨C, hz⟩ : ∃ C : Mat24, c • (S.transpose * E * S) =
      CPhysZeroPhysicalScaledCongruence176.block (CPhysZeroEncodedBlock0Matching180.Ahat t) (CPhysZeroEncodedBlock0Matching180.Bhat t)
        (CPhysZeroEncodedBlock0Matching180.Bhat t).transpose C :=
    ⟨_, CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1⟩
  -- All 64 encoded entries are 1600 times the physical entries at the κ-pairing.
  have hentry : ∀ a b : Fin 8, B557.pev (B557.pget BZB.P_zbg0 a.val b.val) t =
      1600 * (c • (S.transpose * E * S)) (κ a) (κ b) := by
    intro a b
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · obtain ⟨i, rfl⟩ := exists_castAdd a ha
      obtain ⟨j, rfl⟩ := exists_castAdd b hb
      rw [hz, show κ (Fin.castAdd 4 i) = _ from kappa_castAdd i,
        show κ (Fin.castAdd 4 j) = _ from kappa_castAdd j, block_ul]
      exact upper_upper t i j
    · obtain ⟨i, rfl⟩ := exists_castAdd a ha
      obtain ⟨j, rfl⟩ := exists_natAdd b (by omega)
      rw [hz, show κ (Fin.castAdd 4 i) = _ from kappa_castAdd i,
        show κ (Fin.natAdd 4 j) = _ from kappa_natAdd j, block_ur]
      exact upper_lower t ht1 i j
    · obtain ⟨i, rfl⟩ := exists_natAdd a (by omega)
      obtain ⟨j, rfl⟩ := exists_castAdd b hb
      rw [hz, show κ (Fin.natAdd 4 i) = _ from kappa_natAdd i,
        show κ (Fin.castAdd 4 j) = _ from kappa_castAdd j, block_ll]
      exact lower_upper t ht1 i j
    · exact CPhysZeroBlock0PhysicalLowerTransport195.literal_encoded_zero_block_0_lower
        t ht0 ht1 a b (by omega) (by omega)
  have hpos := BZB.pos_zbg0 t ht0.le ht1.le x
  have hsum : (∑ i : Fin 8, ∑ j : Fin 8,
      B557.pev (B557.pget BZB.P_zbg0 i j) t * x i * x j) =
      1600 * ∑ a : Fin 8, ∑ b : Fin 8,
        (c • (S.transpose * E * S)) (κ a) (κ b) * x a * x b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hentry a b]
    ring
  rw [hsum] at hpos
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 1600)).mp hpos

end CPhysZeroBlock0PhysicalPositivity222
