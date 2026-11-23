import CPhysZeroLowerResidual602
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlock0PhysicalLowerTransport195

/-- Generic coordinate fact for a fresh `k : Fin 4`: the literal `κ` sends the
lower half `4 + k` of `Fin 8` to the value-jet coordinate `24 + idx k`. -/
theorem kappa_natAdd (k : Fin 4) :
    (![0, 1, 2, 3, 24, 25, 26, 27] : Fin 8 → Fin (24 + 24)) (Fin.natAdd 4 k) =
      Fin.natAdd 24 (CPhysZeroLowerCoefficients602.idx k) := by
  fin_cases k <;> rfl

/-- Generic lower pullback: the lower-right entry of the accepted 2x2 block. -/
theorem block_lower (A B C D : Mat24) (x y : Fin 24) :
    CPhysZeroPhysicalScaledCongruence176.block A B C D
      (Fin.natAdd 24 x) (Fin.natAdd 24 y) = D x y := by
  simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_right]

/-- Every `a : Fin 8` with `4 ≤ a.val` is `Fin.natAdd 4 i` for some `i : Fin 4`. -/
theorem exists_natAdd (a : Fin 8) (ha : 4 ≤ a.val) :
    ∃ i : Fin 4, a = Fin.natAdd 4 i :=
  ⟨⟨a.val - 4, by omega⟩, by
    apply Fin.ext
    rw [Fin.coe_natAdd]
    show a.val = 4 + (a.val - 4)
    omega⟩

theorem natAdd_val (k : Fin 4) : (Fin.natAdd 4 k : Fin 8).val = k.val + 4 := by
  rw [Fin.coe_natAdd]; omega

theorem literal_encoded_zero_block_0_lower
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 8) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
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
  let κ : Fin 8 → Fin (24 + 24) :=
    ![0, 1, 2, 3, 24, 25, 26, 27];
  B557.pev (B557.pget BZB.P_zbg0 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  obtain ⟨A, B, C, hz⟩ : ∃ A B C : Mat24, c • (S.transpose * E * S) =
      CPhysZeroPhysicalScaledCongruence176.block A B C
        (CPhysZeroBlock0LowerMatching602.Chat t) :=
    ⟨_, _, _, CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1⟩
  have hk : ∀ i : Fin 4, κ (Fin.natAdd 4 i) =
      Fin.natAdd 24 (CPhysZeroLowerCoefficients602.idx i) := kappa_natAdd
  obtain ⟨i, rfl⟩ := exists_natAdd a ha
  obtain ⟨j, rfl⟩ := exists_natAdd b hb
  rw [hz, hk i, hk j, block_lower, natAdd_val i, natAdd_val j]
  exact CPhysZeroBlock0LowerMatching602.lower_match t ht0 ht1 i j

end CPhysZeroBlock0PhysicalLowerTransport195
