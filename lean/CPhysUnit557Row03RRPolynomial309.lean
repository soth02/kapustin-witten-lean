import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557ModeBlockCompression275
import Cert557
import Dense03Meridian
import Dense03TableValues
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557Row03RRPolynomial309

/-! ### Helper definitions and fast reductions for Row 3 RR -/

noncomputable def d_poly (z : ℝ) : ℝ := 1 + z ^ 2
noncomputable def b_poly (z : ℝ) : ℝ := 1 - z ^ 2
noncomputable def k_poly (z : ℝ) : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4
noncomputable def e_poly (z : ℝ) : ℝ := 4 * z - d_poly z

noncomputable def A48 (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  ∑ l : Fin 8, (e_poly z ^ l.val * d_poly z ^ (7 - l.val)) • Dense03.Cj l

noncomputable def B48 (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e_poly z ^ (l.val - 1) * d_poly z ^ (8 - l.val)) • Dense03.Cj l

noncomputable def Λ48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM

noncomputable def Gc24 : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)

noncomputable def rho48 (A : Matrix (Fin 24) (Fin 24) ℂ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  fun i j =>
    Fin.addCases
      (fun r : Fin 24 => Fin.addCases
        (fun q : Fin 24 => (A r q).re)
        (fun q : Fin 24 => -(A r q).im) j)
      (fun r : Fin 24 => Fin.addCases
        (fun q : Fin 24 => (A r q).im)
        (fun q : Fin 24 => (A r q).re) j) i

theorem Pc_apply (z : ℝ) (i j : Fin (24 + 24)) :
    Dense03.Pc z i j =
      (9 * d_poly z ^ 20) * rho48 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b_poly z))) i j +
      (4 * (556 / 557 : ℝ) * z ^ 2 * k_poly z ^ 2 * d_poly z ^ 18) *
        ((CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) i j + 2 * Λ48 i j + (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i j) +
      (((556 / 557 : ℝ) / 4 - (1 / 557 : ℝ)) * k_poly z ^ 2 * d_poly z ^ 20) * (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i j +
      (48 * z ^ 2 * k_poly z * d_poly z ^ 20) *
        rho48 (Complex.I • ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L)) i j -
      (144 * z ^ 2 * b_poly z ^ 2 * d_poly z ^ 20) *
        rho48 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) i j +
      (4 * z ^ 2 * k_poly z ^ 2 * d_poly z ^ 9 * (2 * d_poly z ^ 2 - 16 * z ^ 2)) * A48 z i j +
      (8 * z ^ 3 * b_poly z ^ 2 * k_poly z ^ 2 * d_poly z ^ 8) * B48 z i j -
      (16 * z ^ 4 * k_poly z ^ 2 * d_poly z ^ 9) * ((Λ48 * A48 z) i j + (A48 z * Λ48) i j) -
      (16 * z ^ 4 * b_poly z ^ 2 * k_poly z ^ 2 / (556 / 557 : ℝ)) * (A48 z * A48 z) i j := by
  rfl

/-! ### Layer 1-3: Generator rows on Fin 8 and Fin 24 -/

theorem vec8_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : (![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → α) 3 = a3 := rfl
theorem vec8_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : (![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → α) 4 = a4 := rfl
theorem vec8_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : (![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → α) 5 = a5 := rfl
theorem vec8_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : (![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → α) 6 = a6 := rfl

theorem j_row0 (q : Fin 8) : j 0 q = 0 := by
  fin_cases q <;>
    norm_num [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row1 (q : Fin 8) : j 1 q = 0 := by
  fin_cases q <;>
    norm_num [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row3 (q : Fin 8) : j 3 q = if q = 6 then -1 else 0 := by
  fin_cases q <;>
    norm_num [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    norm_num [vec8_3, Fin.coe_ofNat_eq_mod]

theorem j_row4 (q : Fin 8) : j 4 q = 0 := by
  fin_cases q <;>
    norm_num [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    norm_num [vec8_4, Fin.coe_ofNat_eq_mod]

theorem j_row5 (q : Fin 8) : j 5 q = 0 := by
  fin_cases q <;>
    norm_num [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    norm_num [vec8_5, Fin.coe_ofNat_eq_mod]

theorem j_row6 (q : Fin 8) : j 6 q = if q = 3 then 1 else 0 := by
  fin_cases q <;>
    norm_num [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    norm_num [vec8_6, Fin.coe_ofNat_eq_mod]

theorem L_row3 (c : Fin 24) : L 3 c = 0 := by
  fin_cases c <;>
    norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row0 (c : Fin 24) : G 0 c = 0 := by
  change j (slot 0) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 0) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 0) (slot c) * adT (fibre 0) (fibre c) = _
  rw [show slot 0 = 0 from rfl, show fibre 0 = 0 from rfl, j_row0]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row3 (c : Fin 24) : G 3 c = 0 := by
  change j (slot 3) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 3) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 3) (slot c) * adT (fibre 3) (fibre c) = _
  rw [show slot 3 = 1 from rfl, show fibre 3 = 0 from rfl, j_row1]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row9 (c : Fin 24) : G 9 c = if c = 18 then -1 else 0 := by
  change j (slot 9) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 9) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 9) (slot c) * adT (fibre 9) (fibre c) = _
  rw [show slot 9 = 3 from rfl, show fibre 9 = 0 from rfl, j_row3]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row13 (c : Fin 24) : G 13 c = if c = 14 then -1 else 0 := by
  change j (slot 13) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 13) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 13) (slot c) * adT (fibre 13) (fibre c) = _
  rw [show slot 13 = 4 from rfl, show fibre 13 = 1 from rfl, j_row4]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row14 (c : Fin 24) : G 14 c = if c = 13 then 1 else 0 := by
  change j (slot 14) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 14) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 14) (slot c) * adT (fibre 14) (fibre c) = _
  rw [show slot 14 = 4 from rfl, show fibre 14 = 2 from rfl, j_row4]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> rfl

theorem G_row16 (c : Fin 24) : G 16 c = if c = 17 then -1 else 0 := by
  change j (slot 16) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 16) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 16) (slot c) * adT (fibre 16) (fibre c) = _
  rw [show slot 16 = 5 from rfl, show fibre 16 = 1 from rfl, j_row5]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row17 (c : Fin 24) : G 17 c = if c = 16 then 1 else 0 := by
  change j (slot 17) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 17) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 17) (slot c) * adT (fibre 17) (fibre c) = _
  rw [show slot 17 = 5 from rfl, show fibre 17 = 2 from rfl, j_row5]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> rfl

theorem G_row18 (c : Fin 24) : G 18 c = if c = 9 then 1 else 0 := by
  change j (slot 18) (slot c) * (1 : Matrix (Fin 3) (Fin 3) ℝ) (fibre 18) (fibre c) +
    (1 : Matrix (Fin 8) (Fin 8) ℝ) (slot 18) (slot c) * adT (fibre 18) (fibre c) = _
  rw [show slot 18 = 6 from rfl, show fibre 18 = 0 from rfl, j_row6]
  fin_cases c <;>
    norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_mul_row3 (M : Mat24) (c : Fin 24) : (L * M) 3 c = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun k _ => by rw [L_row3, zero_mul])

theorem G_mul_row0 (M : Mat24) (c : Fin 24) : (G * M) 0 c = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun k _ => by rw [G_row0, zero_mul])

theorem G_mul_row3 (M : Mat24) (c : Fin 24) : (G * M) 3 c = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun k _ => by rw [G_row3, zero_mul])

theorem G_mul_row9 (M : Mat24) (c : Fin 24) : (G * M) 9 c = -M 18 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 18]
  · rw [G_row9, if_pos rfl]; ring
  · intro k _ hk; rw [G_row9, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 18))

theorem G_mul_row13 (M : Mat24) (c : Fin 24) : (G * M) 13 c = -M 14 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 14]
  · rw [G_row13, if_pos rfl]; ring
  · intro k _ hk; rw [G_row13, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 14))

theorem G_mul_row14 (M : Mat24) (c : Fin 24) : (G * M) 14 c = M 13 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 13]
  · rw [G_row14, if_pos rfl]; ring
  · intro k _ hk; rw [G_row14, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 13))

theorem G_mul_row16 (M : Mat24) (c : Fin 24) : (G * M) 16 c = -M 17 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 17]
  · rw [G_row16, if_pos rfl]; ring
  · intro k _ hk; rw [G_row16, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 17))

theorem G_mul_row17 (M : Mat24) (c : Fin 24) : (G * M) 17 c = M 16 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 16]
  · rw [G_row17, if_pos rfl]; ring
  · intro k _ hk; rw [G_row17, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 16))

theorem G_mul_row18 (M : Mat24) (c : Fin 24) : (G * M) 18 c = M 9 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 9]
  · rw [G_row18, if_pos rfl]; ring
  · intro k _ hk; rw [G_row18, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 9))

/-! ### Layer 4-5: ModeM^2, Lambda, rho48, and meridian on Row 3 -/

theorem modeSq_3_c (c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 3) (Fin.castAdd 24 c) =
      if (3 : Fin 24) = c then 1 else 0 := by
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr, G_mul_row3, sub_zero]

theorem Λ48_3_cast (c : Fin 24) :
    Λ48 (Fin.castAdd 24 3) (Fin.castAdd 24 c) = if (3 : Fin 24) = c then 1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, Matrix.mul_assoc, G_mul_row3, G_mul_row3]
  ring

theorem Λ48_3_nat (c : Fin 24) :
    Λ48 (Fin.castAdd 24 3) (Fin.natAdd 24 c) = 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri, Matrix.mul_assoc, G_row3, G_mul_row3]
  ring

theorem Λ48_row3 (k : Fin (24 + 24)) :
    Λ48 3 k = if k = 3 then 1 else 0 := by
  change Λ48 (Fin.castAdd 24 3) k = if k = Fin.castAdd 24 3 then 1 else 0
  induction k using Fin.addCases with
  | left c =>
    rw [Λ48_3_cast]
    simp only [Fin.castAdd_inj]
    by_cases h : c = 3 <;> simp [h, eq_comm]
  | right c =>
    rw [Λ48_3_nat]
    have hne : Fin.natAdd 24 c ≠ Fin.castAdd 24 3 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [if_neg hne]

theorem Λ48_mul_row3 (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (Λ48 * M) 3 j = M 3 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 3]
  · rw [Λ48_row3, if_pos rfl, one_mul]
  · intro k _ hk; rw [Λ48_row3, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ 3))

theorem Λ48_13_cast (c : Fin 24) :
    Λ48 (Fin.castAdd 24 13) (Fin.castAdd 24 c) = if (13 : Fin 24) = c then 1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, Matrix.mul_assoc,
    G_mul_row13, G_mul_row13, G_mul_row14, G_mul_row13]
  ring

theorem Λ48_17_cast (c : Fin 24) :
    Λ48 (Fin.castAdd 24 17) (Fin.castAdd 24 c) = if (17 : Fin 24) = c then 1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, Matrix.mul_assoc,
    G_mul_row17, G_mul_row17, G_mul_row16, G_mul_row17]
  ring

theorem Λ48_18_cast (c : Fin 24) :
    Λ48 (Fin.castAdd 24 18) (Fin.castAdd 24 c) = if (18 : Fin 24) = c then 1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, Matrix.mul_assoc,
    G_mul_row18, G_mul_row18, G_mul_row9, G_mul_row18]
  ring

theorem Λ48_24_cast (c : Fin 24) :
    Λ48 (Fin.natAdd 24 0) (Fin.castAdd 24 c) = 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, Matrix.mul_assoc, G_row0, G_mul_row0]
  ring

theorem Λ48_33_cast (c : Fin 24) :
    Λ48 (Fin.natAdd 24 9) (Fin.castAdd 24 c) = if c = 18 then 1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, Matrix.mul_assoc, G_mul_row9, G_mul_row18, G_row9]
  split_ifs <;> ring

theorem Λ48_38_cast (c : Fin 24) :
    Λ48 (Fin.natAdd 24 14) (Fin.castAdd 24 c) = if c = 13 then -1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, Matrix.mul_assoc, G_mul_row14, G_mul_row13, G_row14]
  split_ifs <;> ring

theorem Λ48_40_cast (c : Fin 24) :
    Λ48 (Fin.natAdd 24 16) (Fin.castAdd 24 c) = if c = 17 then 1 else 0 := by
  unfold Λ48
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, Matrix.mul_assoc, G_mul_row16, G_mul_row17, G_row16]
  split_ifs <;> ring

theorem rho48_lift_rr (M : Mat24) (r c : Fin 24) :
    rho48 (CPhysOutputHermitianSymmetries134.lift M) (Fin.castAdd 24 r) (Fin.castAdd 24 c) = M r c := by
  simp [rho48, CPhysOutputHermitianSymmetries134.lift]

theorem rho48_GL_row3 (c : Fin 24) :
    rho48 (Complex.I • ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.castAdd 24 3) (Fin.castAdd 24 c) = 0 := by
  have h1 : ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L) 3 c = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 3]
    · simp [Gc24, G_row3, CPhysOutputHermitianSymmetries134.lift, L_row3]
    · intro k _ hk
      have hne : (3 : Fin 24) ≠ k := Ne.symm hk
      simp [Gc24, G_row3, Matrix.one_apply, hne]
    · intro h; exact False.elim (h (Finset.mem_univ 3))
  simp only [rho48, Fin.addCases_left, Matrix.smul_apply, smul_eq_mul, h1, mul_zero, Complex.zero_re]

theorem rho48_LL_row3 (c : Fin 24) :
    rho48 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.castAdd 24 3) (Fin.castAdd 24 c) = 0 := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul, rho48_lift_rr, L_mul_row3]

/-! ### Layer 6: Group 3 support, Cj extraction, and A48/B48 polynomials -/

noncomputable def g3_idx : List ℕ := [3, 13, 17, 18, 24, 33, 38, 40]

noncomputable def raw3_table : List (List (List ℚ)) := [
    
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    
  ]

noncomputable def raw3_get (k r c : ℕ) : ℚ :=
  ((raw3_table.getD k []).getD (g3_idx.idxOf r) []).getD (g3_idx.idxOf c) 0

theorem g3_mem_idx_iff (r : Fin (24 + 24))
    (hr : r.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ)) (b : Fin 8) :
    (r.val ∈ (![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
        [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
        [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]] : Fin 8 → List ℕ) b) ↔ b = 3 := by
  revert r b; decide

theorem Cj_g3_raw (k : Fin 8) (r c : Fin (24 + 24))
    (hr : r.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ))
    (hc : c.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ)) :
    Dense03.Cj k r c = (raw3_get k.val r.val c.val : ℝ) := by
  unfold Dense03.Cj
  rw [Finset.sum_eq_single 3]
  · have h3r : r.val ∈ (![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
        [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
        [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]] : Fin 8 → List ℕ) 3 := (g3_mem_idx_iff r hr 3).mpr rfl
    have h3c : c.val ∈ (![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
        [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
        [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]] : Fin 8 → List ℕ) 3 := (g3_mem_idx_iff c hc 3).mpr rfl
    exact (if_pos ⟨h3r, h3c⟩).trans rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((g3_mem_idx_iff r hr b).mp h.1))
  · intro h; exact False.elim (h (Finset.mem_univ 3))

theorem idx_row3_outside (s : Fin (24 + 24))
    (hs : s.val ∉ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ)) (b : Fin 8) :
    ¬ ((3 : Fin (24 + 24)).val ∈ (![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
        [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
        [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]] : Fin 8 → List ℕ) b ∧
       s.val ∈ (![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
        [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
        [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]] : Fin 8 → List ℕ) b) := by
  revert s b; decide

theorem Cj_3_outside (k : Fin 8) (s : Fin (24 + 24))
    (hs : s.val ∉ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ)) :
    Dense03.Cj k 3 s = 0 := by
  unfold Dense03.Cj
  exact Finset.sum_eq_zero (fun b _ => if_neg (idx_row3_outside s hs b))

theorem A48_3_outside (z : ℝ) (s : Fin (24 + 24))
    (hs : s.val ∉ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ)) :
    A48 z 3 s = 0 := by
  unfold A48
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero (fun l _ => by rw [Matrix.smul_apply, Cj_3_outside l s hs, smul_zero])

theorem not_mem_S_val (s : Fin (24 + 24))
    (hs : s ∉ ({3, 13, 17, 18, 24, 33, 38, 40} : Finset (Fin (24 + 24)))) :
    s.val ∉ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) := by
  revert s; decide

theorem sum48_g3 (F : Fin (24 + 24) → ℝ)
    (hF : ∀ s : Fin (24 + 24), s.val ∉ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) → F s = 0) :
    (∑ s : Fin (24 + 24), F s) =
      F 3 + F 13 + F 17 + F 18 + F 24 + F 33 + F 38 + F 40 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({3, 13, 17, 18, 24, 33, 38, 40} : Finset (Fin (24 + 24))))
    (fun s _ hs => hF s (not_mem_S_val s hs))]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem A48_mul_row3 (z : ℝ) (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (A48 z * M) 3 j =
      A48 z 3 3 * M 3 j + A48 z 3 13 * M 13 j + A48 z 3 17 * M 17 j + A48 z 3 18 * M 18 j +
      A48 z 3 24 * M 24 j + A48 z 3 33 * M 33 j + A48 z 3 38 * M 38 j + A48 z 3 40 * M 40 j := by
  rw [Matrix.mul_apply]
  exact sum48_g3 (fun s => A48 z 3 s * M s j) (fun s hs => by dsimp only []; rw [A48_3_outside z s hs, zero_mul])

theorem sum_fin8_matrix (F : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (r c : Fin (24 + 24)) :
    (∑ l : Fin 8, F l) r c =
      F 0 r c + F 1 r c + F 2 r c + F 3 r c + F 4 r c + F 5 r c + F 6 r c + F 7 r c := by
  rw [Matrix.sum_apply, Fin.sum_univ_eight]

noncomputable def polyA (z : ℝ) (q0 q1 q2 q3 q4 q5 q6 q7 : ℚ) : ℝ :=
  (e_poly z ^ 0 * d_poly z ^ 7) * (q0 : ℝ) +
  (e_poly z ^ 1 * d_poly z ^ 6) * (q1 : ℝ) +
  (e_poly z ^ 2 * d_poly z ^ 5) * (q2 : ℝ) +
  (e_poly z ^ 3 * d_poly z ^ 4) * (q3 : ℝ) +
  (e_poly z ^ 4 * d_poly z ^ 3) * (q4 : ℝ) +
  (e_poly z ^ 5 * d_poly z ^ 2) * (q5 : ℝ) +
  (e_poly z ^ 6 * d_poly z ^ 1) * (q6 : ℝ) +
  (e_poly z ^ 7 * d_poly z ^ 0) * (q7 : ℝ)

noncomputable def polyB (z : ℝ) (q0 q1 q2 q3 q4 q5 q6 q7 : ℚ) : ℝ :=
  (2 * ((0 : ℕ) : ℝ) * e_poly z ^ 0 * d_poly z ^ 8) * (q0 : ℝ) +
  (2 * ((1 : ℕ) : ℝ) * e_poly z ^ 0 * d_poly z ^ 7) * (q1 : ℝ) +
  (2 * ((2 : ℕ) : ℝ) * e_poly z ^ 1 * d_poly z ^ 6) * (q2 : ℝ) +
  (2 * ((3 : ℕ) : ℝ) * e_poly z ^ 2 * d_poly z ^ 5) * (q3 : ℝ) +
  (2 * ((4 : ℕ) : ℝ) * e_poly z ^ 3 * d_poly z ^ 4) * (q4 : ℝ) +
  (2 * ((5 : ℕ) : ℝ) * e_poly z ^ 4 * d_poly z ^ 3) * (q5 : ℝ) +
  (2 * ((6 : ℕ) : ℝ) * e_poly z ^ 5 * d_poly z ^ 2) * (q6 : ℝ) +
  (2 * ((7 : ℕ) : ℝ) * e_poly z ^ 6 * d_poly z ^ 1) * (q7 : ℝ)

theorem A48_g3_eq (z : ℝ) (r c : Fin (24 + 24))
    (hr : r.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ))
    (hc : c.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ))
    (q0 q1 q2 q3 q4 q5 q6 q7 : ℚ)
    (hq0 : raw3_get 0 r.val c.val = q0) (hq1 : raw3_get 1 r.val c.val = q1)
    (hq2 : raw3_get 2 r.val c.val = q2) (hq3 : raw3_get 3 r.val c.val = q3)
    (hq4 : raw3_get 4 r.val c.val = q4) (hq5 : raw3_get 5 r.val c.val = q5)
    (hq6 : raw3_get 6 r.val c.val = q6) (hq7 : raw3_get 7 r.val c.val = q7) :
    A48 z r c = polyA z q0 q1 q2 q3 q4 q5 q6 q7 := by
  unfold A48
  rw [sum_fin8_matrix]
  simp only [Matrix.smul_apply, smul_eq_mul,
    Cj_g3_raw 0 r c hr hc, Cj_g3_raw 1 r c hr hc, Cj_g3_raw 2 r c hr hc, Cj_g3_raw 3 r c hr hc,
    Cj_g3_raw 4 r c hr hc, Cj_g3_raw 5 r c hr hc, Cj_g3_raw 6 r c hr hc, Cj_g3_raw 7 r c hr hc]
  change polyA z (raw3_get 0 r.val c.val) (raw3_get 1 r.val c.val) (raw3_get 2 r.val c.val)
    (raw3_get 3 r.val c.val) (raw3_get 4 r.val c.val) (raw3_get 5 r.val c.val)
    (raw3_get 6 r.val c.val) (raw3_get 7 r.val c.val) = _
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]

theorem B48_g3_eq (z : ℝ) (r c : Fin (24 + 24))
    (hr : r.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ))
    (hc : c.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ))
    (q0 q1 q2 q3 q4 q5 q6 q7 : ℚ)
    (hq0 : raw3_get 0 r.val c.val = q0) (hq1 : raw3_get 1 r.val c.val = q1)
    (hq2 : raw3_get 2 r.val c.val = q2) (hq3 : raw3_get 3 r.val c.val = q3)
    (hq4 : raw3_get 4 r.val c.val = q4) (hq5 : raw3_get 5 r.val c.val = q5)
    (hq6 : raw3_get 6 r.val c.val = q6) (hq7 : raw3_get 7 r.val c.val = q7) :
    B48 z r c = polyB z q0 q1 q2 q3 q4 q5 q6 q7 := by
  unfold B48
  rw [sum_fin8_matrix]
  simp only [Matrix.smul_apply, smul_eq_mul,
    Cj_g3_raw 0 r c hr hc, Cj_g3_raw 1 r c hr hc, Cj_g3_raw 2 r c hr hc, Cj_g3_raw 3 r c hr hc,
    Cj_g3_raw 4 r c hr hc, Cj_g3_raw 5 r c hr hc, Cj_g3_raw 6 r c hr hc, Cj_g3_raw 7 r c hr hc]
  change polyB z (raw3_get 0 r.val c.val) (raw3_get 1 r.val c.val) (raw3_get 2 r.val c.val)
    (raw3_get 3 r.val c.val) (raw3_get 4 r.val c.val) (raw3_get 5 r.val c.val)
    (raw3_get 6 r.val c.val) (raw3_get 7 r.val c.val) = _
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]

noncomputable def cA0 (z : ℝ) : ℝ := polyA z (-25061 / 1000000 : ℚ) (59509 / 1000000 : ℚ) (26619 / 1000000 : ℚ) (12507 / 1000000 : ℚ) (-1167 / 250000 : ℚ) (-3943 / 1000000 : ℚ) (-98 / 15625 : ℚ) (-1241 / 250000 : ℚ)
noncomputable def cA1 (z : ℝ) : ℝ := polyA z (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ)
noncomputable def cA2 (z : ℝ) : ℝ := polyA z (-27071 / 250000 : ℚ) (214281 / 1000000 : ℚ) (33713 / 1000000 : ℚ) (59857 / 1000000 : ℚ) (-72843 / 1000000 : ℚ) (-2577 / 100000 : ℚ) (-48439 / 1000000 : ℚ) (-30411 / 1000000 : ℚ)
noncomputable def cA3 (z : ℝ) : ℝ := polyA z (27071 / 250000 : ℚ) (-214281 / 1000000 : ℚ) (-33713 / 1000000 : ℚ) (-59857 / 1000000 : ℚ) (72843 / 1000000 : ℚ) (2577 / 100000 : ℚ) (48439 / 1000000 : ℚ) (30411 / 1000000 : ℚ)
noncomputable def cA4 (z : ℝ) : ℝ := polyA z (-22527 / 200000 : ℚ) (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ)
noncomputable def cA5 (z : ℝ) : ℝ := polyA z (-9411 / 1000000 : ℚ) (26939 / 200000 : ℚ) (-246317 / 1000000 : ℚ) (205049 / 1000000 : ℚ) (-130493 / 1000000 : ℚ) (5019 / 125000 : ℚ) (-45601 / 1000000 : ℚ) (5313 / 1000000 : ℚ)
noncomputable def cA6 (z : ℝ) : ℝ := polyA z (-25911 / 1000000 : ℚ) (-48017 / 200000 : ℚ) (58747 / 125000 : ℚ) (-79573 / 200000 : ℚ) (138297 / 500000 : ℚ) (-97863 / 1000000 : ℚ) (932 / 15625 : ℚ) (-29149 / 500000 : ℚ)
noncomputable def cA7 (z : ℝ) : ℝ := polyA z (134731 / 500000 : ℚ) (486087 / 1000000 : ℚ) (-431311 / 500000 : ℚ) (792249 / 1000000 : ℚ) (-112287 / 200000 : ℚ) (1419 / 6250 : ℚ) (-11751 / 100000 : ℚ) (18111 / 250000 : ℚ)
noncomputable def cA8 (z : ℝ) : ℝ := polyA z (25911 / 1000000 : ℚ) (48017 / 200000 : ℚ) (-58747 / 125000 : ℚ) (79573 / 200000 : ℚ) (-138297 / 500000 : ℚ) (97863 / 1000000 : ℚ) (-932 / 15625 : ℚ) (29149 / 500000 : ℚ)
noncomputable def cA9 (z : ℝ) : ℝ := polyA z (-134731 / 500000 : ℚ) (-486087 / 1000000 : ℚ) (431311 / 500000 : ℚ) (-792249 / 1000000 : ℚ) (112287 / 200000 : ℚ) (-1419 / 6250 : ℚ) (11751 / 100000 : ℚ) (-18111 / 250000 : ℚ)
noncomputable def cA10 (z : ℝ) : ℝ := polyA z (9411 / 1000000 : ℚ) (-26939 / 200000 : ℚ) (246317 / 1000000 : ℚ) (-205049 / 1000000 : ℚ) (130493 / 1000000 : ℚ) (-5019 / 125000 : ℚ) (45601 / 1000000 : ℚ) (-5313 / 1000000 : ℚ)

theorem cA0_eq (z : ℝ) : cA0 z = (-72491 / 1000000 : ℝ) + (45633 / 250000 : ℝ) * z + (-336493 / 1000000 : ℝ) * z ^ 2 + (-315509 / 125000 : ℝ) * z ^ 3 + (23577401 / 1000000 : ℝ) * z ^ 4 + (-20996849 / 250000 : ℝ) * z ^ 5 + (188544927 / 1000000 : ℝ) * z ^ 6 + (-3048647 / 12500 : ℝ) * z ^ 7 + (188544927 / 1000000 : ℝ) * z ^ 8 + (-20996849 / 250000 : ℝ) * z ^ 9 + (23577401 / 1000000 : ℝ) * z ^ 10 + (-315509 / 125000 : ℝ) * z ^ 11 + (-336493 / 1000000 : ℝ) * z ^ 12 + (45633 / 250000 : ℝ) * z ^ 13 + (-72491 / 1000000 : ℝ) * z ^ 14 := by
  unfold cA0 polyA e_poly d_poly
  push_cast
  ring

theorem cA1_eq (z : ℝ) : cA1 z = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  unfold cA1 polyA e_poly d_poly
  push_cast
  ring

theorem cA2_eq (z : ℝ) : cA2 z = (-41381 / 100000 : ℝ) + (113341 / 50000 : ℝ) * z + (-950739 / 100000 : ℝ) * z ^ 2 + (1683507 / 125000 : ℝ) * z ^ 3 + (29535491 / 500000 : ℝ) * z ^ 4 + (-87316641 / 250000 : ℝ) * z ^ 5 + (447695637 / 500000 : ℝ) * z ^ 6 + (-76199339 / 62500 : ℝ) * z ^ 7 + (447695637 / 500000 : ℝ) * z ^ 8 + (-87316641 / 250000 : ℝ) * z ^ 9 + (29535491 / 500000 : ℝ) * z ^ 10 + (1683507 / 125000 : ℝ) * z ^ 11 + (-950739 / 100000 : ℝ) * z ^ 12 + (113341 / 50000 : ℝ) * z ^ 13 + (-41381 / 100000 : ℝ) * z ^ 14 := by
  unfold cA2 polyA e_poly d_poly
  push_cast
  ring

theorem cA5_eq (z : ℝ) : cA5 z = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  unfold cA5 polyA e_poly d_poly
  push_cast
  ring

theorem cA6_eq (z : ℝ) : cA6 z = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  unfold cA6 polyA e_poly d_poly
  push_cast
  ring

theorem cA7_eq (z : ℝ) : cA7 z = (-113997 / 40000 : ℝ) + (4590593 / 125000 : ℝ) * z + (-214547123 / 1000000 : ℝ) * z ^ 2 + (10909659 / 12500 : ℝ) * z ^ 3 + (-513502373 / 200000 : ℝ) * z ^ 4 + (141821859 / 25000 : ℝ) * z ^ 5 + (-9208184783 / 1000000 : ℝ) * z ^ 6 + (339392977 / 31250 : ℝ) * z ^ 7 + (-9208184783 / 1000000 : ℝ) * z ^ 8 + (141821859 / 25000 : ℝ) * z ^ 9 + (-513502373 / 200000 : ℝ) * z ^ 10 + (10909659 / 12500 : ℝ) * z ^ 11 + (-214547123 / 1000000 : ℝ) * z ^ 12 + (4590593 / 125000 : ℝ) * z ^ 13 + (-113997 / 40000 : ℝ) * z ^ 14 := by
  unfold cA7 polyA e_poly d_poly
  push_cast
  ring

theorem cA3_neg (z : ℝ) : cA3 z = -cA2 z := by
  unfold cA3 cA2 polyA
  push_cast
  ring

theorem cA4_neg (z : ℝ) : cA4 z = -cA1 z := by
  unfold cA4 cA1 polyA
  push_cast
  ring

theorem cA8_neg (z : ℝ) : cA8 z = -cA6 z := by
  unfold cA8 cA6 polyA
  push_cast
  ring

theorem cA9_neg (z : ℝ) : cA9 z = -cA7 z := by
  unfold cA9 cA7 polyA
  push_cast
  ring

theorem cA10_neg (z : ℝ) : cA10 z = -cA5 z := by
  unfold cA10 cA5 polyA
  push_cast
  ring

noncomputable def cB0 (z : ℝ) : ℝ := polyB z (-25061 / 1000000 : ℚ) (59509 / 1000000 : ℚ) (26619 / 1000000 : ℚ) (12507 / 1000000 : ℚ) (-1167 / 250000 : ℚ) (-3943 / 1000000 : ℚ) (-98 / 15625 : ℚ) (-1241 / 250000 : ℚ)
theorem cB0_eq (z : ℝ) : cB0 z = (45633 / 500000 : ℝ) + (2671 / 15625 : ℝ) * z + (-2395017 / 500000 : ℝ) * z ^ 2 + (773682 / 15625 : ℝ) * z ^ 3 + (-102924347 / 500000 : ℝ) * z ^ 4 + (8538081 / 15625 : ℝ) * z ^ 5 + (-438806333 / 500000 : ℝ) * z ^ 6 + (3106828 / 3125 : ℝ) * z ^ 7 + (-438806333 / 500000 : ℝ) * z ^ 8 + (8538081 / 15625 : ℝ) * z ^ 9 + (-102924347 / 500000 : ℝ) * z ^ 10 + (773682 / 15625 : ℝ) * z ^ 11 + (-2395017 / 500000 : ℝ) * z ^ 12 + (2671 / 15625 : ℝ) * z ^ 13 + (45633 / 500000 : ℝ) * z ^ 14 := by
  unfold cB0 polyB e_poly d_poly
  push_cast
  ring

noncomputable def cB1 (z : ℝ) : ℝ := polyB z (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ)
theorem cB1_eq (z : ℝ) : cB1 z = (-325201 / 500000 : ℝ) + (20511 / 3125 : ℝ) * z + (-19228279 / 500000 : ℝ) * z ^ 2 + (2197482 / 15625 : ℝ) * z ^ 3 + (-190517221 / 500000 : ℝ) * z ^ 4 + (2228529 / 3125 : ℝ) * z ^ 5 + (-519289747 / 500000 : ℝ) * z ^ 6 + (18095436 / 15625 : ℝ) * z ^ 7 + (-519289747 / 500000 : ℝ) * z ^ 8 + (2228529 / 3125 : ℝ) * z ^ 9 + (-190517221 / 500000 : ℝ) * z ^ 10 + (2197482 / 15625 : ℝ) * z ^ 11 + (-19228279 / 500000 : ℝ) * z ^ 12 + (20511 / 3125 : ℝ) * z ^ 13 + (-325201 / 500000 : ℝ) * z ^ 14 := by
  unfold cB1 polyB e_poly d_poly
  push_cast
  ring

noncomputable def cB2 (z : ℝ) : ℝ := polyB z (-27071 / 250000 : ℚ) (214281 / 1000000 : ℚ) (33713 / 1000000 : ℚ) (59857 / 1000000 : ℚ) (-72843 / 1000000 : ℚ) (-2577 / 100000 : ℚ) (-48439 / 1000000 : ℚ) (-30411 / 1000000 : ℚ)
theorem cB2_eq (z : ℝ) : cB2 z = (113341 / 100000 : ℝ) + (-41317 / 6250 : ℝ) * z + (3867287 / 500000 : ℝ) * z ^ 2 + (2530701 / 15625 : ℝ) * z ^ 3 + (-93403839 / 100000 : ℝ) * z ^ 4 + (17049813 / 6250 : ℝ) * z ^ 5 + (-2288371277 / 500000 : ℝ) * z ^ 6 + (79981078 / 15625 : ℝ) * z ^ 7 + (-2288371277 / 500000 : ℝ) * z ^ 8 + (17049813 / 6250 : ℝ) * z ^ 9 + (-93403839 / 100000 : ℝ) * z ^ 10 + (2530701 / 15625 : ℝ) * z ^ 11 + (3867287 / 500000 : ℝ) * z ^ 12 + (-41317 / 6250 : ℝ) * z ^ 13 + (113341 / 100000 : ℝ) * z ^ 14 := by
  unfold cB2 polyB e_poly d_poly
  push_cast
  ring

theorem A48_3_3 (z : ℝ) : A48 z 3 3 = cA0 z :=
  A48_g3_eq z 3 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_13 (z : ℝ) : A48 z 3 13 = cA1 z :=
  A48_g3_eq z 3 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_17 (z : ℝ) : A48 z 3 17 = cA1 z :=
  A48_g3_eq z 3 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_18 (z : ℝ) : A48 z 3 18 = cA2 z :=
  A48_g3_eq z 3 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_24 (z : ℝ) : A48 z 3 24 = cA0 z :=
  A48_g3_eq z 3 24 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_33 (z : ℝ) : A48 z 3 33 = cA3 z :=
  A48_g3_eq z 3 33 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_38 (z : ℝ) : A48 z 3 38 = cA4 z :=
  A48_g3_eq z 3 38 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_3_40 (z : ℝ) : A48 z 3 40 = cA1 z :=
  A48_g3_eq z 3 40 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_13_3 (z : ℝ) : A48 z 13 3 = cA1 z :=
  A48_g3_eq z 13 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_13_13 (z : ℝ) : A48 z 13 13 = cA5 z :=
  A48_g3_eq z 13 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_13_17 (z : ℝ) : A48 z 13 17 = cA5 z :=
  A48_g3_eq z 13 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_13_18 (z : ℝ) : A48 z 13 18 = cA6 z :=
  A48_g3_eq z 13 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_17_3 (z : ℝ) : A48 z 17 3 = cA1 z :=
  A48_g3_eq z 17 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_17_13 (z : ℝ) : A48 z 17 13 = cA5 z :=
  A48_g3_eq z 17 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_17_17 (z : ℝ) : A48 z 17 17 = cA5 z :=
  A48_g3_eq z 17 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_17_18 (z : ℝ) : A48 z 17 18 = cA6 z :=
  A48_g3_eq z 17 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_18_3 (z : ℝ) : A48 z 18 3 = cA2 z :=
  A48_g3_eq z 18 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_18_13 (z : ℝ) : A48 z 18 13 = cA6 z :=
  A48_g3_eq z 18 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_18_17 (z : ℝ) : A48 z 18 17 = cA6 z :=
  A48_g3_eq z 18 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_18_18 (z : ℝ) : A48 z 18 18 = cA7 z :=
  A48_g3_eq z 18 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_24_3 (z : ℝ) : A48 z 24 3 = cA0 z :=
  A48_g3_eq z 24 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_24_13 (z : ℝ) : A48 z 24 13 = cA1 z :=
  A48_g3_eq z 24 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_24_17 (z : ℝ) : A48 z 24 17 = cA1 z :=
  A48_g3_eq z 24 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_24_18 (z : ℝ) : A48 z 24 18 = cA2 z :=
  A48_g3_eq z 24 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_33_3 (z : ℝ) : A48 z 33 3 = cA3 z :=
  A48_g3_eq z 33 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_33_13 (z : ℝ) : A48 z 33 13 = cA8 z :=
  A48_g3_eq z 33 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_33_17 (z : ℝ) : A48 z 33 17 = cA8 z :=
  A48_g3_eq z 33 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_33_18 (z : ℝ) : A48 z 33 18 = cA9 z :=
  A48_g3_eq z 33 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_38_3 (z : ℝ) : A48 z 38 3 = cA4 z :=
  A48_g3_eq z 38 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_38_13 (z : ℝ) : A48 z 38 13 = cA10 z :=
  A48_g3_eq z 38 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_38_17 (z : ℝ) : A48 z 38 17 = cA10 z :=
  A48_g3_eq z 38 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_38_18 (z : ℝ) : A48 z 38 18 = cA8 z :=
  A48_g3_eq z 38 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_40_3 (z : ℝ) : A48 z 40 3 = cA1 z :=
  A48_g3_eq z 40 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_40_13 (z : ℝ) : A48 z 40 13 = cA5 z :=
  A48_g3_eq z 40 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_40_17 (z : ℝ) : A48 z 40 17 = cA5 z :=
  A48_g3_eq z 40 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem A48_40_18 (z : ℝ) : A48 z 40 18 = cA6 z :=
  A48_g3_eq z 40 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

theorem B48_3_3 (z : ℝ) : B48 z 3 3 = cB0 z :=
  B48_g3_eq z 3 3 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem B48_3_13 (z : ℝ) : B48 z 3 13 = cB1 z :=
  B48_g3_eq z 3 13 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem B48_3_17 (z : ℝ) : B48 z 3 17 = cB1 z :=
  B48_g3_eq z 3 17 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
theorem B48_3_18 (z : ℝ) : B48 z 3 18 = cB2 z :=
  B48_g3_eq z 3 18 (by decide) (by decide) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### Layer 7: Fast Horner step, pre-expanded squares, and four RR entry identities -/

theorem pev_step8 (a0 a1 a2 a3 a4 a5 a6 a7 : Int) (rest : List Int) (z : ℝ) :
    B557.pev (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) z =
      (a0 : ℝ) + (a1 : ℝ) * z + (a2 : ℝ) * z ^ 2 + (a3 : ℝ) * z ^ 3 +
      (a4 : ℝ) * z ^ 4 + (a5 : ℝ) * z ^ 5 + (a6 : ℝ) * z ^ 6 + (a7 : ℝ) * z ^ 7 +
      z ^ 8 * B557.pev rest z := by
  simp only [B557.pev_cons]
  ring

theorem pev_qp3_3 (z : ℝ) : B557.pev Dense03.qp3_3 z = (195781500000000000 : ℝ) + (4703287763763000000 : ℝ) * z ^ 2 + (190784362986000000 : ℝ) * z ^ 3 + (60553123402649599857 : ℝ) * z ^ 4 + (5297071994112594168 : ℝ) * z ^ 5 + (523141923543399289576 : ℝ) * z ^ 6 + (139603275546860320200 : ℝ) * z ^ 7 + (2882251215747622930166 : ℝ) * z ^ 8 + (2234450300755305366408 : ℝ) * z ^ 9 + (10888852062607937496296 : ℝ) * z ^ 10 + (17007671101596286897464 : ℝ) * z ^ 11 + (-9688575272646454849443 : ℝ) * z ^ 12 + (352717724391082911172320 : ℝ) * z ^ 13 + (-1284250880482733364159584 : ℝ) * z ^ 14 + (4791939365398062371832992 : ℝ) * z ^ 15 + (-12128410231237536359197048 : ℝ) * z ^ 16 + (26465343144049176785871648 : ℝ) * z ^ 17 + (-44164045489444427854079648 : ℝ) * z ^ 18 + (59673086550277742071068896 : ℝ) * z ^ 19 + (-55062145435331648114552526 : ℝ) * z ^ 20 + (22996805290705730495089552 : ℝ) * z ^ 21 + (38326364402009430911311984 : ℝ) * z ^ 22 + (-97390717526006385418213648 : ℝ) * z ^ 23 + (125256727283228985902420740 : ℝ) * z ^ 24 + (-97390717526006385418213648 : ℝ) * z ^ 25 + (38326364402009430911311984 : ℝ) * z ^ 26 + (22996805290705730495089552 : ℝ) * z ^ 27 + (-55062145435331648114552526 : ℝ) * z ^ 28 + (59673086550277742071068896 : ℝ) * z ^ 29 + (-44164045489444427854079648 : ℝ) * z ^ 30 + (26465343144049176785871648 : ℝ) * z ^ 31 + (-12128410231237536359197048 : ℝ) * z ^ 32 + (4791939365398062371832992 : ℝ) * z ^ 33 + (-1284250880482733364159584 : ℝ) * z ^ 34 + (352717724391082911172320 : ℝ) * z ^ 35 + (-9688575272646454849443 : ℝ) * z ^ 36 + (17007671101596286897464 : ℝ) * z ^ 37 + (10888852062607937496296 : ℝ) * z ^ 38 + (2234450300755305366408 : ℝ) * z ^ 39 + (2882251215747622930166 : ℝ) * z ^ 40 + (139603275546860320200 : ℝ) * z ^ 41 + (523141923543399289576 : ℝ) * z ^ 42 + (5297071994112594168 : ℝ) * z ^ 43 + (60553123402649599857 : ℝ) * z ^ 44 + (190784362986000000 : ℝ) * z ^ 45 + (4703287763763000000 : ℝ) * z ^ 46 + (195781500000000000 : ℝ) * z ^ 48 := by
  unfold Dense03.qp3_3
  rw [pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, B557.pev_cons, B557.pev_nil]
  push_cast
  ring

theorem mul_Λ48_3_3 (z : ℝ) :
    (A48 z * Λ48) 3 3 = cA0 z := by
  rw [A48_mul_row3 z Λ48 3,
    A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40]
  change cA0 z * Λ48 (Fin.castAdd 24 3) (Fin.castAdd 24 3) +
    cA1 z * Λ48 (Fin.castAdd 24 13) (Fin.castAdd 24 3) +
    cA1 z * Λ48 (Fin.castAdd 24 17) (Fin.castAdd 24 3) +
    cA2 z * Λ48 (Fin.castAdd 24 18) (Fin.castAdd 24 3) +
    cA0 z * Λ48 (Fin.natAdd 24 0) (Fin.castAdd 24 3) +
    cA3 z * Λ48 (Fin.natAdd 24 9) (Fin.castAdd 24 3) +
    cA4 z * Λ48 (Fin.natAdd 24 14) (Fin.castAdd 24 3) +
    cA1 z * Λ48 (Fin.natAdd 24 16) (Fin.castAdd 24 3) = _
  rw [Λ48_3_cast, Λ48_13_cast, Λ48_17_cast, Λ48_18_cast,
    Λ48_24_cast, Λ48_33_cast, Λ48_38_cast, Λ48_40_cast, cA3_neg, cA4_neg]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sq_3_3 (z : ℝ) : (A48 z * A48 z) 3 3 = (296239074623 / 500000000000 : ℝ) + (-396962392831 / 62500000000 : ℝ) * z + (2457378484549 / 50000000000 : ℝ) * z ^ 2 + (-15853919974147 / 62500000000 : ℝ) * z ^ 3 + (19209981295661 / 20000000000 : ℝ) * z ^ 4 + (-83085226012081 / 31250000000 : ℝ) * z ^ 5 + (680363726225669 / 125000000000 : ℝ) * z ^ 6 + (-69593655203157 / 6250000000 : ℝ) * z ^ 7 + (22090546300783191 / 500000000000 : ℝ) * z ^ 8 + (-13796909658536069 / 62500000000 : ℝ) * z ^ 9 + (211161351466280887 / 250000000000 : ℝ) * z ^ 10 + (-146362386971588761 / 62500000000 : ℝ) * z ^ 11 + (2400586485006874629 / 500000000000 : ℝ) * z ^ 12 + (-115187073057381387 / 15625000000 : ℝ) * z ^ 13 + (106304487253185943 / 12500000000 : ℝ) * z ^ 14 + (-115187073057381387 / 15625000000 : ℝ) * z ^ 15 + (2400586485006874629 / 500000000000 : ℝ) * z ^ 16 + (-146362386971588761 / 62500000000 : ℝ) * z ^ 17 + (211161351466280887 / 250000000000 : ℝ) * z ^ 18 + (-13796909658536069 / 62500000000 : ℝ) * z ^ 19 + (22090546300783191 / 500000000000 : ℝ) * z ^ 20 + (-69593655203157 / 6250000000 : ℝ) * z ^ 21 + (680363726225669 / 125000000000 : ℝ) * z ^ 22 + (-83085226012081 / 31250000000 : ℝ) * z ^ 23 + (19209981295661 / 20000000000 : ℝ) * z ^ 24 + (-15853919974147 / 62500000000 : ℝ) * z ^ 25 + (2457378484549 / 50000000000 : ℝ) * z ^ 26 + (-396962392831 / 62500000000 : ℝ) * z ^ 27 + (296239074623 / 500000000000 : ℝ) * z ^ 28 := by
  have h1 : (A48 z * A48 z) 3 3 = 2 * cA0 z ^ 2 + 4 * cA1 z ^ 2 + 2 * cA2 z ^ 2 := by
    rw [A48_mul_row3 z (A48 z) 3, A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40, A48_13_3, A48_17_3, A48_18_3, A48_24_3, A48_33_3, A48_38_3, A48_40_3]
    simp only [cA3_neg, cA4_neg, cA8_neg, cA9_neg, cA10_neg]
    ring
  rw [h1, cA0_eq, cA1_eq, cA2_eq]
  ring

set_option maxHeartbeats 400000 in
theorem entry_3_3 (z : ℝ) :
    Dense03.Q z (3 : Fin (24 + 24)) (3 : Fin (24 + 24)) =
      Dense03.Pc z (3 : Fin (24 + 24)) (3 : Fin (24 + 24)) := by
  have hQ : Dense03.Q z (3 : Fin (24 + 24)) (3 : Fin (24 + 24)) =
      B557.pev Dense03.qp3_3 z / 9677875000000000 := Dense03.table_value_3_3 z
  rw [hQ, pev_qp3_3, Pc_apply]
  have h_rho1 : rho48 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b_poly z))) 3 3 =
      ZPN209.litN (2 * z) (b_poly z) 3 3 := rho48_lift_rr _ 3 3
  have h_GL : rho48 (Complex.I • ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L)) 3 3 = 0 :=
    rho48_GL_row3 3
  have h_LL : rho48 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 3 3 = 0 :=
    rho48_LL_row3 3
  have h_msq : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 3 3 =
      if (3 : Fin 24) = 3 then 1 else 0 := modeSq_3_c 3
  have h_one : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 3 3 =
      if (3 : Fin (24 + 24)) = 3 then 1 else 0 := rfl
  rw [h_rho1, Dense03.meridian_row3, h_GL, h_LL, h_msq, Λ48_row3, h_one,
    Λ48_mul_row3, mul_Λ48_3_3, sq_3_3, A48_3_3, B48_3_3]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [cA0_eq, cB0_eq]
  unfold d_poly b_poly k_poly
  ring

theorem pev_qp3_13 (z : ℝ) : B557.pev Dense03.qp3_13 z = (170501008023000000 : ℝ) * z ^ 2 + (2356690000758000000 : ℝ) * z ^ 3 + (13950832799189786877 : ℝ) * z ^ 4 + (-37053646640374640160 : ℝ) * z ^ 5 + (708978504717257474856 : ℝ) * z ^ 6 + (-3424784269001903335776 : ℝ) * z ^ 7 + (18825086882656703792190 : ℝ) * z ^ 8 + (-69433991064201434330720 : ℝ) * z ^ 9 + (224382797989564868712488 : ℝ) * z ^ 10 + (-519257632019296631871264 : ℝ) * z ^ 11 + (802367985444705774006777 : ℝ) * z ^ 12 + (149779701335116405540608 : ℝ) * z ^ 13 + (-5652560918120099590749024 : ℝ) * z ^ 14 + (22688986653955248871936128 : ℝ) * z ^ 15 + (-59854646788226516154397208 : ℝ) * z ^ 16 + (121669262337005946846507648 : ℝ) * z ^ 17 + (-195279193470576652345255584 : ℝ) * z ^ 18 + (243273993310996246417519744 : ℝ) * z ^ 19 + (-210534152303518182580844022 : ℝ) * z ^ 20 + (61545489488653735605444672 : ℝ) * z ^ 21 + (178410667059220195572380400 : ℝ) * z ^ 22 + (-408205914170069123840770880 : ℝ) * z ^ 23 + (503949029681588487204184500 : ℝ) * z ^ 24 + (-408330752254037123840770880 : ℝ) * z ^ 25 + (178410667059220195572380400 : ℝ) * z ^ 26 + (61233394278733735605444672 : ℝ) * z ^ 27 + (-210534152303518182580844022 : ℝ) * z ^ 28 + (242913883453396246417519744 : ℝ) * z ^ 29 + (-195279193470576652345255584 : ℝ) * z ^ 30 + (121381174450925946846507648 : ℝ) * z ^ 31 + (-59854646788226516154397208 : ℝ) * z ^ 32 + (22516133922307248871936128 : ℝ) * z ^ 33 + (-5652560918120099590749024 : ℝ) * z ^ 34 + (70555532663116405540608 : ℝ) * z ^ 35 + (802367985444705774006777 : ℝ) * z ^ 36 + (-546795444659296631871264 : ℝ) * z ^ 37 + (224382797989564868712488 : ℝ) * z ^ 38 + (-76494968664201434330720 : ℝ) * z ^ 39 + (18825086882656703792190 : ℝ) * z ^ 40 + (-4688327629001903335776 : ℝ) * z ^ 41 + (708978504717257474856 : ℝ) * z ^ 42 + (-178273198640374640160 : ℝ) * z ^ 43 + (13950832799189786877 : ℝ) * z ^ 44 + (-5075917999242000000 : ℝ) * z ^ 45 + (170501008023000000 : ℝ) * z ^ 46 := by
  unfold Dense03.qp3_13
  rw [pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, B557.pev_cons, B557.pev_nil]
  push_cast
  ring

theorem mul_Λ48_3_13 (z : ℝ) :
    (A48 z * Λ48) 3 13 = 2 * cA1 z := by
  rw [A48_mul_row3 z Λ48 13,
    A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40]
  change cA0 z * Λ48 (Fin.castAdd 24 3) (Fin.castAdd 24 13) +
    cA1 z * Λ48 (Fin.castAdd 24 13) (Fin.castAdd 24 13) +
    cA1 z * Λ48 (Fin.castAdd 24 17) (Fin.castAdd 24 13) +
    cA2 z * Λ48 (Fin.castAdd 24 18) (Fin.castAdd 24 13) +
    cA0 z * Λ48 (Fin.natAdd 24 0) (Fin.castAdd 24 13) +
    cA3 z * Λ48 (Fin.natAdd 24 9) (Fin.castAdd 24 13) +
    cA4 z * Λ48 (Fin.natAdd 24 14) (Fin.castAdd 24 13) +
    cA1 z * Λ48 (Fin.natAdd 24 16) (Fin.castAdd 24 13) = _
  rw [Λ48_3_cast, Λ48_13_cast, Λ48_17_cast, Λ48_18_cast,
    Λ48_24_cast, Λ48_33_cast, Λ48_38_cast, Λ48_40_cast, cA3_neg, cA4_neg]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem sq_3_13 (z : ℝ) : (A48 z * A48 z) 3 13 = (-1069084659597 / 500000000000 : ℝ) + (113292730361 / 3125000000 : ℝ) * z + (-16815398069423 / 50000000000 : ℝ) * z ^ 2 + (34097024229633 / 15625000000 : ℝ) * z ^ 3 + (-5283123952706719 / 500000000000 : ℝ) * z ^ 4 + (304757901442983 / 7812500000 : ℝ) * z ^ 5 + (-13449896305815471 / 125000000000 : ℝ) * z ^ 6 + (61690528569847 / 312500000 : ℝ) * z ^ 7 + (-45257942834828757 / 500000000000 : ℝ) * z ^ 8 + (-575312833374529 / 625000000 : ℝ) * z ^ 9 + (1044077088780543291 / 250000000000 : ℝ) * z ^ 10 + (-171802461067295909 / 15625000000 : ℝ) * z ^ 11 + (10472768047230794241 / 500000000000 : ℝ) * z ^ 12 + (-119083579594145691 / 3906250000 : ℝ) * z ^ 13 + (2156222868265714887 / 62500000000 : ℝ) * z ^ 14 + (-119083579594145691 / 3906250000 : ℝ) * z ^ 15 + (10472768047230794241 / 500000000000 : ℝ) * z ^ 16 + (-171802461067295909 / 15625000000 : ℝ) * z ^ 17 + (1044077088780543291 / 250000000000 : ℝ) * z ^ 18 + (-575312833374529 / 625000000 : ℝ) * z ^ 19 + (-45257942834828757 / 500000000000 : ℝ) * z ^ 20 + (61690528569847 / 312500000 : ℝ) * z ^ 21 + (-13449896305815471 / 125000000000 : ℝ) * z ^ 22 + (304757901442983 / 7812500000 : ℝ) * z ^ 23 + (-5283123952706719 / 500000000000 : ℝ) * z ^ 24 + (34097024229633 / 15625000000 : ℝ) * z ^ 25 + (-16815398069423 / 50000000000 : ℝ) * z ^ 26 + (113292730361 / 3125000000 : ℝ) * z ^ 27 + (-1069084659597 / 500000000000 : ℝ) * z ^ 28 := by
  have h1 : (A48 z * A48 z) 3 13 = 2 * (cA0 z * cA1 z) + 4 * (cA1 z * cA5 z) + 2 * (cA2 z * cA6 z) := by
    rw [A48_mul_row3 z (A48 z) 13, A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40, A48_13_13, A48_17_13, A48_18_13, A48_24_13, A48_33_13, A48_38_13, A48_40_13]
    simp only [cA3_neg, cA4_neg, cA8_neg, cA9_neg, cA10_neg]
    ring
  rw [h1, cA0_eq, cA1_eq, cA2_eq, cA5_eq, cA6_eq]
  ring

set_option maxHeartbeats 400000 in
theorem entry_3_13 (z : ℝ) :
    Dense03.Q z (3 : Fin (24 + 24)) (13 : Fin (24 + 24)) =
      Dense03.Pc z (3 : Fin (24 + 24)) (13 : Fin (24 + 24)) := by
  have hQ : Dense03.Q z (3 : Fin (24 + 24)) (13 : Fin (24 + 24)) =
      B557.pev Dense03.qp3_13 z / 9677875000000000 := Dense03.table_value_3_13 z
  rw [hQ, pev_qp3_13, Pc_apply]
  have h_rho1 : rho48 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b_poly z))) 3 13 =
      ZPN209.litN (2 * z) (b_poly z) 3 13 := rho48_lift_rr _ 3 13
  have h_GL : rho48 (Complex.I • ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L)) 3 13 = 0 :=
    rho48_GL_row3 13
  have h_LL : rho48 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 3 13 = 0 :=
    rho48_LL_row3 13
  have h_msq : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 3 13 =
      if (3 : Fin 24) = 13 then 1 else 0 := modeSq_3_c 13
  have h_one : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 3 13 =
      if (3 : Fin (24 + 24)) = 13 then 1 else 0 := rfl
  rw [h_rho1, Dense03.meridian_row3, h_GL, h_LL, h_msq, Λ48_row3, h_one,
    Λ48_mul_row3, mul_Λ48_3_13, sq_3_13, A48_3_13, B48_3_13]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [cA1_eq, cB1_eq]
  unfold d_poly b_poly k_poly
  ring

theorem pev_qp3_17 (z : ℝ) : B557.pev Dense03.qp3_17 z = (170501008023000000 : ℝ) * z ^ 2 + (2356690000758000000 : ℝ) * z ^ 3 + (13950832799189786877 : ℝ) * z ^ 4 + (-37053646640374640160 : ℝ) * z ^ 5 + (708978504717257474856 : ℝ) * z ^ 6 + (-3424784269001903335776 : ℝ) * z ^ 7 + (18825086882656703792190 : ℝ) * z ^ 8 + (-69433991064201434330720 : ℝ) * z ^ 9 + (224382797989564868712488 : ℝ) * z ^ 10 + (-519257632019296631871264 : ℝ) * z ^ 11 + (802367985444705774006777 : ℝ) * z ^ 12 + (149779701335116405540608 : ℝ) * z ^ 13 + (-5652560918120099590749024 : ℝ) * z ^ 14 + (22688986653955248871936128 : ℝ) * z ^ 15 + (-59854646788226516154397208 : ℝ) * z ^ 16 + (121669262337005946846507648 : ℝ) * z ^ 17 + (-195279193470576652345255584 : ℝ) * z ^ 18 + (243273993310996246417519744 : ℝ) * z ^ 19 + (-210534152303518182580844022 : ℝ) * z ^ 20 + (61545489488653735605444672 : ℝ) * z ^ 21 + (178410667059220195572380400 : ℝ) * z ^ 22 + (-408205914170069123840770880 : ℝ) * z ^ 23 + (503949029681588487204184500 : ℝ) * z ^ 24 + (-408330752254037123840770880 : ℝ) * z ^ 25 + (178410667059220195572380400 : ℝ) * z ^ 26 + (61233394278733735605444672 : ℝ) * z ^ 27 + (-210534152303518182580844022 : ℝ) * z ^ 28 + (242913883453396246417519744 : ℝ) * z ^ 29 + (-195279193470576652345255584 : ℝ) * z ^ 30 + (121381174450925946846507648 : ℝ) * z ^ 31 + (-59854646788226516154397208 : ℝ) * z ^ 32 + (22516133922307248871936128 : ℝ) * z ^ 33 + (-5652560918120099590749024 : ℝ) * z ^ 34 + (70555532663116405540608 : ℝ) * z ^ 35 + (802367985444705774006777 : ℝ) * z ^ 36 + (-546795444659296631871264 : ℝ) * z ^ 37 + (224382797989564868712488 : ℝ) * z ^ 38 + (-76494968664201434330720 : ℝ) * z ^ 39 + (18825086882656703792190 : ℝ) * z ^ 40 + (-4688327629001903335776 : ℝ) * z ^ 41 + (708978504717257474856 : ℝ) * z ^ 42 + (-178273198640374640160 : ℝ) * z ^ 43 + (13950832799189786877 : ℝ) * z ^ 44 + (-5075917999242000000 : ℝ) * z ^ 45 + (170501008023000000 : ℝ) * z ^ 46 := by
  unfold Dense03.qp3_17
  rw [pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, B557.pev_cons, B557.pev_nil]
  push_cast
  ring

theorem mul_Λ48_3_17 (z : ℝ) :
    (A48 z * Λ48) 3 17 = 2 * cA1 z := by
  rw [A48_mul_row3 z Λ48 17,
    A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40]
  change cA0 z * Λ48 (Fin.castAdd 24 3) (Fin.castAdd 24 17) +
    cA1 z * Λ48 (Fin.castAdd 24 13) (Fin.castAdd 24 17) +
    cA1 z * Λ48 (Fin.castAdd 24 17) (Fin.castAdd 24 17) +
    cA2 z * Λ48 (Fin.castAdd 24 18) (Fin.castAdd 24 17) +
    cA0 z * Λ48 (Fin.natAdd 24 0) (Fin.castAdd 24 17) +
    cA3 z * Λ48 (Fin.natAdd 24 9) (Fin.castAdd 24 17) +
    cA4 z * Λ48 (Fin.natAdd 24 14) (Fin.castAdd 24 17) +
    cA1 z * Λ48 (Fin.natAdd 24 16) (Fin.castAdd 24 17) = _
  rw [Λ48_3_cast, Λ48_13_cast, Λ48_17_cast, Λ48_18_cast,
    Λ48_24_cast, Λ48_33_cast, Λ48_38_cast, Λ48_40_cast, cA3_neg, cA4_neg]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem sq_3_17 (z : ℝ) : (A48 z * A48 z) 3 17 = (-1069084659597 / 500000000000 : ℝ) + (113292730361 / 3125000000 : ℝ) * z + (-16815398069423 / 50000000000 : ℝ) * z ^ 2 + (34097024229633 / 15625000000 : ℝ) * z ^ 3 + (-5283123952706719 / 500000000000 : ℝ) * z ^ 4 + (304757901442983 / 7812500000 : ℝ) * z ^ 5 + (-13449896305815471 / 125000000000 : ℝ) * z ^ 6 + (61690528569847 / 312500000 : ℝ) * z ^ 7 + (-45257942834828757 / 500000000000 : ℝ) * z ^ 8 + (-575312833374529 / 625000000 : ℝ) * z ^ 9 + (1044077088780543291 / 250000000000 : ℝ) * z ^ 10 + (-171802461067295909 / 15625000000 : ℝ) * z ^ 11 + (10472768047230794241 / 500000000000 : ℝ) * z ^ 12 + (-119083579594145691 / 3906250000 : ℝ) * z ^ 13 + (2156222868265714887 / 62500000000 : ℝ) * z ^ 14 + (-119083579594145691 / 3906250000 : ℝ) * z ^ 15 + (10472768047230794241 / 500000000000 : ℝ) * z ^ 16 + (-171802461067295909 / 15625000000 : ℝ) * z ^ 17 + (1044077088780543291 / 250000000000 : ℝ) * z ^ 18 + (-575312833374529 / 625000000 : ℝ) * z ^ 19 + (-45257942834828757 / 500000000000 : ℝ) * z ^ 20 + (61690528569847 / 312500000 : ℝ) * z ^ 21 + (-13449896305815471 / 125000000000 : ℝ) * z ^ 22 + (304757901442983 / 7812500000 : ℝ) * z ^ 23 + (-5283123952706719 / 500000000000 : ℝ) * z ^ 24 + (34097024229633 / 15625000000 : ℝ) * z ^ 25 + (-16815398069423 / 50000000000 : ℝ) * z ^ 26 + (113292730361 / 3125000000 : ℝ) * z ^ 27 + (-1069084659597 / 500000000000 : ℝ) * z ^ 28 := by
  have h1 : (A48 z * A48 z) 3 17 = 2 * (cA0 z * cA1 z) + 4 * (cA1 z * cA5 z) + 2 * (cA2 z * cA6 z) := by
    rw [A48_mul_row3 z (A48 z) 17, A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40, A48_13_17, A48_17_17, A48_18_17, A48_24_17, A48_33_17, A48_38_17, A48_40_17]
    simp only [cA3_neg, cA4_neg, cA8_neg, cA9_neg, cA10_neg]
    ring
  rw [h1, cA0_eq, cA1_eq, cA2_eq, cA5_eq, cA6_eq]
  ring

set_option maxHeartbeats 400000 in
theorem entry_3_17 (z : ℝ) :
    Dense03.Q z (3 : Fin (24 + 24)) (17 : Fin (24 + 24)) =
      Dense03.Pc z (3 : Fin (24 + 24)) (17 : Fin (24 + 24)) := by
  have hQ : Dense03.Q z (3 : Fin (24 + 24)) (17 : Fin (24 + 24)) =
      B557.pev Dense03.qp3_17 z / 9677875000000000 := Dense03.table_value_3_17 z
  rw [hQ, pev_qp3_17, Pc_apply]
  have h_rho1 : rho48 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b_poly z))) 3 17 =
      ZPN209.litN (2 * z) (b_poly z) 3 17 := rho48_lift_rr _ 3 17
  have h_GL : rho48 (Complex.I • ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L)) 3 17 = 0 :=
    rho48_GL_row3 17
  have h_LL : rho48 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 3 17 = 0 :=
    rho48_LL_row3 17
  have h_msq : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 3 17 =
      if (3 : Fin 24) = 17 then 1 else 0 := modeSq_3_c 17
  have h_one : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 3 17 =
      if (3 : Fin (24 + 24)) = 17 then 1 else 0 := rfl
  rw [h_rho1, Dense03.meridian_row3, h_GL, h_LL, h_msq, Λ48_row3, h_one,
    Λ48_mul_row3, mul_Λ48_3_17, sq_3_17, A48_3_17, B48_3_17]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [cA1_eq, cB1_eq]
  unfold d_poly b_poly k_poly
  ring

theorem pev_qp3_18 (z : ℝ) : B557.pev Dense03.qp3_18 z = (-288345704670000000 : ℝ) * z ^ 2 + (2369304065610000000 : ℝ) * z ^ 3 + (-18969970319093256324 : ℝ) * z ^ 4 + (135349351258015513008 : ℝ) * z ^ 5 + (-901803834523562481136 : ℝ) * z ^ 6 + (5813307258463686291216 : ℝ) * z ^ 7 + (-29974029680523132644152 : ℝ) * z ^ 8 + (126918638186180762321808 : ℝ) * z ^ 9 + (-427308919408830517455472 : ℝ) * z ^ 10 + (1150126594523122601845040 : ℝ) * z ^ 11 + (-2341725058863832568262708 : ℝ) * z ^ 12 + (3037383523265247051174720 : ℝ) * z ^ 13 + (411252546538165994088384 : ℝ) * z ^ 14 + (-15908778441175802242871744 : ℝ) * z ^ 15 + (54114710470079451148106592 : ℝ) * z ^ 16 + (-120930469278418831382988480 : ℝ) * z ^ 17 + (202680967513013569520822080 : ℝ) * z ^ 18 + (-256239175637078130215834432 : ℝ) * z ^ 19 + (218168980498971439720699064 : ℝ) * z ^ 20 + (-46607381495166228010512736 : ℝ) * z ^ 21 + (-228910528366735403355577120 : ℝ) * z ^ 22 + (492790434329685284525061600 : ℝ) * z ^ 23 + (-602353196639106901400078416 : ℝ) * z ^ 24 + (492790434329685284525061600 : ℝ) * z ^ 25 + (-228910528366735403355577120 : ℝ) * z ^ 26 + (-46607381495166228010512736 : ℝ) * z ^ 27 + (218168980498971439720699064 : ℝ) * z ^ 28 + (-256239175637078130215834432 : ℝ) * z ^ 29 + (202680967513013569520822080 : ℝ) * z ^ 30 + (-120930469278418831382988480 : ℝ) * z ^ 31 + (54114710470079451148106592 : ℝ) * z ^ 32 + (-15908778441175802242871744 : ℝ) * z ^ 33 + (411252546538165994088384 : ℝ) * z ^ 34 + (3037383523265247051174720 : ℝ) * z ^ 35 + (-2341725058863832568262708 : ℝ) * z ^ 36 + (1150126594523122601845040 : ℝ) * z ^ 37 + (-427308919408830517455472 : ℝ) * z ^ 38 + (126918638186180762321808 : ℝ) * z ^ 39 + (-29974029680523132644152 : ℝ) * z ^ 40 + (5813307258463686291216 : ℝ) * z ^ 41 + (-901803834523562481136 : ℝ) * z ^ 42 + (135349351258015513008 : ℝ) * z ^ 43 + (-18969970319093256324 : ℝ) * z ^ 44 + (2369304065610000000 : ℝ) * z ^ 45 + (-288345704670000000 : ℝ) * z ^ 46 := by
  unfold Dense03.qp3_18
  rw [pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, pev_step8, B557.pev_cons, B557.pev_nil]
  push_cast
  ring

theorem mul_Λ48_3_18 (z : ℝ) :
    (A48 z * Λ48) 3 18 = 0 := by
  rw [A48_mul_row3 z Λ48 18,
    A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40]
  change cA0 z * Λ48 (Fin.castAdd 24 3) (Fin.castAdd 24 18) +
    cA1 z * Λ48 (Fin.castAdd 24 13) (Fin.castAdd 24 18) +
    cA1 z * Λ48 (Fin.castAdd 24 17) (Fin.castAdd 24 18) +
    cA2 z * Λ48 (Fin.castAdd 24 18) (Fin.castAdd 24 18) +
    cA0 z * Λ48 (Fin.natAdd 24 0) (Fin.castAdd 24 18) +
    cA3 z * Λ48 (Fin.natAdd 24 9) (Fin.castAdd 24 18) +
    cA4 z * Λ48 (Fin.natAdd 24 14) (Fin.castAdd 24 18) +
    cA1 z * Λ48 (Fin.natAdd 24 16) (Fin.castAdd 24 18) = _
  rw [Λ48_3_cast, Λ48_13_cast, Λ48_17_cast, Λ48_18_cast,
    Λ48_24_cast, Λ48_33_cast, Λ48_38_cast, Λ48_40_cast, cA3_neg, cA4_neg]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sq_3_18 (z : ℝ) : (A48 z * A48 z) 3 18 = (494952624241 / 125000000000 : ℝ) + (-2203913130243 / 31250000000 : ℝ) * z + (41421775850033 / 62500000000 : ℝ) * z ^ 2 + (-136083589315427 / 31250000000 : ℝ) * z ^ 3 + (2671311116544667 / 125000000000 : ℝ) * z ^ 4 + (-1263642214316639 / 15625000000 : ℝ) * z ^ 5 + (7383019386096517 / 31250000000 : ℝ) * z ^ 6 + (-8009497139792831 / 15625000000 : ℝ) * z ^ 7 + (87616778124863113 / 125000000000 : ℝ) * z ^ 8 + (504425070192371 / 31250000000 : ℝ) * z ^ 9 + (-202679384956310241 / 62500000000 : ℝ) * z ^ 10 + (66108477283242167 / 6250000000 : ℝ) * z ^ 11 + (-2697001454655218069 / 125000000000 : ℝ) * z ^ 12 + (251698378969862023 / 7812500000 : ℝ) * z ^ 13 + (-573537614070673197 / 15625000000 : ℝ) * z ^ 14 + (251698378969862023 / 7812500000 : ℝ) * z ^ 15 + (-2697001454655218069 / 125000000000 : ℝ) * z ^ 16 + (66108477283242167 / 6250000000 : ℝ) * z ^ 17 + (-202679384956310241 / 62500000000 : ℝ) * z ^ 18 + (504425070192371 / 31250000000 : ℝ) * z ^ 19 + (87616778124863113 / 125000000000 : ℝ) * z ^ 20 + (-8009497139792831 / 15625000000 : ℝ) * z ^ 21 + (7383019386096517 / 31250000000 : ℝ) * z ^ 22 + (-1263642214316639 / 15625000000 : ℝ) * z ^ 23 + (2671311116544667 / 125000000000 : ℝ) * z ^ 24 + (-136083589315427 / 31250000000 : ℝ) * z ^ 25 + (41421775850033 / 62500000000 : ℝ) * z ^ 26 + (-2203913130243 / 31250000000 : ℝ) * z ^ 27 + (494952624241 / 125000000000 : ℝ) * z ^ 28 := by
  have h1 : (A48 z * A48 z) 3 18 = 2 * (cA0 z * cA2 z) + 4 * (cA1 z * cA6 z) + 2 * (cA2 z * cA7 z) := by
    rw [A48_mul_row3 z (A48 z) 18, A48_3_3, A48_3_13, A48_3_17, A48_3_18, A48_3_24, A48_3_33, A48_3_38, A48_3_40, A48_13_18, A48_17_18, A48_18_18, A48_24_18, A48_33_18, A48_38_18, A48_40_18]
    simp only [cA3_neg, cA4_neg, cA8_neg, cA9_neg, cA10_neg]
    ring
  rw [h1, cA0_eq, cA1_eq, cA2_eq, cA6_eq, cA7_eq]
  ring

set_option maxHeartbeats 400000 in
theorem entry_3_18 (z : ℝ) :
    Dense03.Q z (3 : Fin (24 + 24)) (18 : Fin (24 + 24)) =
      Dense03.Pc z (3 : Fin (24 + 24)) (18 : Fin (24 + 24)) := by
  have hQ : Dense03.Q z (3 : Fin (24 + 24)) (18 : Fin (24 + 24)) =
      B557.pev Dense03.qp3_18 z / 9677875000000000 := Dense03.table_value_3_18 z
  rw [hQ, pev_qp3_18, Pc_apply]
  have h_rho1 : rho48 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b_poly z))) 3 18 =
      ZPN209.litN (2 * z) (b_poly z) 3 18 := rho48_lift_rr _ 3 18
  have h_GL : rho48 (Complex.I • ((1 - Complex.I • Gc24) * CPhysOutputHermitianSymmetries134.lift L)) 3 18 = 0 :=
    rho48_GL_row3 18
  have h_LL : rho48 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 3 18 = 0 :=
    rho48_LL_row3 18
  have h_msq : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 3 18 =
      if (3 : Fin 24) = 18 then 1 else 0 := modeSq_3_c 18
  have h_one : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 3 18 =
      if (3 : Fin (24 + 24)) = 18 then 1 else 0 := rfl
  rw [h_rho1, Dense03.meridian_row3, h_GL, h_LL, h_msq, Λ48_row3, h_one,
    Λ48_mul_row3, mul_Λ48_3_18, sq_3_18, A48_3_18, B48_3_18]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [cA2_eq, cB2_eq]
  unfold d_poly b_poly k_poly
  ring

theorem literal_unit557_row_03_rr
    (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 3)
    (hj : j.val ∈ ([3, 13, 17, 18] : List ℕ)) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let raw : Fin 8 → List (List (List ℚ)) := ![[
      [
        [(-25061/1000000), (27071/250000), (-22527/200000), (22527/200000), (25061/1000000), (-22527/200000), (-22527/200000), (27071/250000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000), (-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000)],
        [(25061/1000000), (-27071/250000), (22527/200000), (-22527/200000), (-25061/1000000), (22527/200000), (22527/200000), (-27071/250000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)]
      ],
      [
        [(59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500), (-59509/1000000), (4213/62500), (4213/62500), (-214281/1000000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-4213/62500), (48017/200000), (-26939/200000), (26939/200000), (4213/62500), (-26939/200000), (-26939/200000), (48017/200000)],
        [(-59509/1000000), (214281/1000000), (-4213/62500), (4213/62500), (59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)]
      ],
      [
        [(26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000), (-26619/1000000), (5047/500000), (5047/500000), (-33713/1000000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000), (5047/500000), (246317/1000000), (246317/1000000), (-58747/125000)],
        [(-26619/1000000), (33713/1000000), (-5047/500000), (5047/500000), (26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)]
      ],
      [
        [(12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000), (-12507/1000000), (44533/1000000), (44533/1000000), (-59857/1000000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000), (44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000)],
        [(-12507/1000000), (59857/1000000), (-44533/1000000), (44533/1000000), (12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)]
      ],
      [
        [(-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000), (1167/250000), (-16459/1000000), (-16459/1000000), (72843/1000000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000), (-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000)],
        [(1167/250000), (-72843/1000000), (16459/1000000), (-16459/1000000), (-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)]
      ],
      [
        [(-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000), (3943/1000000), (5393/1000000), (5393/1000000), (2577/100000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000), (5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000)],
        [(3943/1000000), (-2577/100000), (-5393/1000000), (5393/1000000), (-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)]
      ],
      [
        [(-98/15625), (48439/1000000), (-863/125000), (863/125000), (98/15625), (-863/125000), (-863/125000), (48439/1000000)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(863/125000), (-932/15625), (45601/1000000), (-45601/1000000), (-863/125000), (45601/1000000), (45601/1000000), (-932/15625)],
        [(98/15625), (-48439/1000000), (863/125000), (-863/125000), (-98/15625), (863/125000), (863/125000), (-48439/1000000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)]
      ],
      [
        [(-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000), (1241/250000), (1451/1000000), (1451/1000000), (30411/1000000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000), (1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000)],
        [(1241/250000), (-30411/1000000), (-1451/1000000), (1451/1000000), (-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)]
      ]
    ],
    [
      [
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000), (8809/500000), (-8809/500000), (-20653/500000), (-5487/62500), (-20653/500000)],
        [(4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000), (4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (-8809/500000), (20653/500000), (-5487/62500), (-20653/500000), (-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (-7391/1000000), (-21171/1000000), (-1803/40000), (-21171/1000000)],
        [(3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (-7391/1000000), (21171/1000000), (-1803/40000), (-21171/1000000), (-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (3223/1000000), (9099/1000000), (19337/1000000), (9099/1000000)],
        [(-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000), (541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (3223/1000000), (-9099/1000000), (19337/1000000), (9099/1000000), (3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000), (19/20000), (-19/20000), (-2707/1000000), (-359/62500), (-2707/1000000)],
        [(7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000), (7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625), (-79/500000), (79/500000), (7/15625), (19/20000), (7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (-19/20000), (2707/1000000), (-359/62500), (-2707/1000000), (-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000), (-1/4000), (1/4000), (361/500000), (1529/1000000), (361/500000)],
        [(-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000), (-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000), (41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (1/4000), (-361/500000), (1529/1000000), (361/500000), (1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000), (63/1000000), (-63/1000000), (-37/200000), (-39/100000), (-37/200000)],
        [(3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000), (3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000), (-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (-63/1000000), (37/200000), (-39/100000), (-37/200000), (-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000), (-1/62500), (1/62500), (23/500000), (49/500000), (23/500000)],
        [(-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000), (-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000), (3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (1/62500), (-23/500000), (49/500000), (23/500000), (1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(1/250000), (1/250000), (-3/250000), (3/125000), (3/250000), (1/250000), (-1/250000), (-3/250000), (-3/125000), (-3/250000)],
        [(1/500000), (1/500000), (-3/500000), (3/250000), (3/500000), (1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000), (-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(-1/250000), (-1/250000), (3/250000), (-3/125000), (-3/250000), (-1/250000), (1/250000), (3/250000), (3/125000), (3/250000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000), (541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000), (303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625), (-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000), (-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000), (41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000), (59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000), (-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000), (-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000), (3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000), (7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000), (-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000), (-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let e : ℝ := 4 * z - d;
    let A48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) • Cj l;
    let B48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) • Cj l;
    let Pclear : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (9 * d ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
      (4 * α * z ^ 2 * k ^ 2 * d ^ 18) •
        (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) * k ^ 2 * d ^ 20) • 1 +
      (48 * z ^ 2 * k * d ^ 20) •
        rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (144 * z ^ 2 * b ^ 2 * d ^ 20) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) +
      (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • A48 +
      (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • B48 -
      (16 * z ^ 4 * k ^ 2 * d ^ 9) • (Λ * A48 + A48 * Λ) -
      (16 * z ^ 4 * b ^ 2 * k ^ 2 / α) • (A48 * A48);
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 :=
      ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
        B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7];
    let den : Fin 8 → ℝ :=
      ![9677875000000000, 9677875000000000, 9677875000000000,
        9677875000000000, 557, 557, 557, 557];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b)
          ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z / den b
      else 0;
    (∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g) →
      Q i j = Pclear i j := by
  intros
  change Dense03.Q z i j = Dense03.Pc z i j
  have hi' : i = 3 := Fin.ext hi
  subst hi'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with hj3 | hj13 | hj17 | hj18
  · have hj' : j = 3 := Fin.ext hj3; subst hj'; exact entry_3_3 z
  · have hj' : j = 13 := Fin.ext hj13; subst hj'; exact entry_3_13 z
  · have hj' : j = 17 := Fin.ext hj17; subst hj'; exact entry_3_17 z
  · have hj' : j = 18 := Fin.ext hj18; subst hj'; exact entry_3_18 z
end CPhysUnit557Row03RRPolynomial309
