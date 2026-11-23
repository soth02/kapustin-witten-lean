import CPhysUnit557Rows04_05Clearing272Entry
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557RawResidualExpansion240
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557NumeratorGroupSupport275

/-! ## Class partition of `Fin 24` and its link to the frozen group table `idx`

`grpCls i` is the block of the 24-index `i`; the blocks are paired by the involution
`grpPartner`; group `g` of the frozen `idx` table has Re-part block `grpRe g` and Im-part block
`grpPartner (grpRe g)` (checked by `decide` against the literal table). -/

noncomputable def grpCls : Fin 24 → Fin 8 :=
  ![0, 2, 3, 1, 3, 2, 4, 6, 7, 0, 2, 3, 3, 1, 0, 2, 0, 1, 1, 3, 2, 5, 7, 6]
noncomputable def grpPartner : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]
noncomputable def grpRe : Fin 8 → Fin 8 := ![0, 2, 3, 1, 4, 6, 7, 5]

theorem grpPartner_invol : ∀ c : Fin 8, grpPartner (grpPartner c) = c := by decide

theorem grp_re_iff : ∀ (g : Fin 8) (r : Fin 24),
    r.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX g ↔ grpCls r = grpRe g := by
  decide +kernel

theorem grp_im_iff : ∀ (g : Fin 8) (r : Fin 24),
    (24 + r.val) ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX g ↔
      grpCls r = grpPartner (grpRe g) := by
  decide +kernel

/-- Even: entries between different blocks vanish. -/
def EvM (A : Mat24) : Prop := ∀ i k, grpCls i ≠ grpCls k → A i k = 0
/-- Odd: row block `c` is supported in the partner block. -/
def OdM (A : Mat24) : Prop := ∀ i k, grpCls k ≠ grpPartner (grpCls i) → A i k = 0

theorem ev_add {A B : Mat24} (hA : EvM A) (hB : EvM B) : EvM (A + B) := by
  intro i k h; rw [Matrix.add_apply, hA i k h, hB i k h, add_zero]
theorem ev_smul {A : Mat24} (c : ℝ) (hA : EvM A) : EvM (c • A) := by
  intro i k h; rw [Matrix.smul_apply, hA i k h, smul_zero]
theorem ev_of_smul {A : Mat24} {c : ℝ} (hc : c ≠ 0) (hA : EvM (c • A)) : EvM A := by
  intro i k h
  have h1 := hA i k h
  rw [Matrix.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hc
theorem od_of_smul {A : Mat24} {c : ℝ} (hc : c ≠ 0) (hA : OdM (c • A)) : OdM A := by
  intro i k h
  have h1 := hA i k h
  rw [Matrix.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hc
theorem od_zero : OdM 0 := by
  intro i k _; rfl
theorem od_mul_od {A B : Mat24} (hA : OdM A) (hB : OdM B) : EvM (A * B) := by
  intro i k h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : grpCls l = grpPartner (grpCls i)
  · rw [hB l k (by rw [hl, grpPartner_invol]; exact fun e => h e.symm), mul_zero]
  · rw [hA i l hl, zero_mul]

/-- Realification of an (even real part, odd imaginary part) complex matrix preserves every group. -/
theorem block_inv (A : Matrix (Fin 24) (Fin 24) ℂ) (E O : Mat24) (hE : EvM E) (hO : OdM O)
    (hre : ∀ r q, (A r q).re = E r q) (him : ∀ r q, (A r q).im = O r q) (g : Fin 8) :
    CPhysUnit557Rows04_05Clearing272Entry.Inv
      (fun i => i.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX g)
      (fun i j => Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i) := by
  intro i k hi hk
  revert hi hk
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i <;>
    refine Fin.addCases (fun q => ?_) (fun q => ?_) k <;> intro hi hk <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.coe_castAdd, Fin.coe_natAdd] at hi hk ⊢
  · rw [grp_re_iff] at hi hk
    rw [hre]; exact hE r q (fun e => hk (e.symm.trans hi))
  · rw [grp_re_iff] at hi
    rw [grp_im_iff] at hk
    rw [him, hO r q (fun e => hk (by rw [e, hi])), neg_zero]
  · rw [grp_im_iff] at hi
    rw [grp_re_iff] at hk
    rw [him]; exact hO r q (fun e => hk (by rw [e, hi, grpPartner_invol]))
  · rw [grp_im_iff] at hi hk
    rw [hre]; exact hE r q (fun e => hk (e.symm.trans hi))

/-! ## Monomial (partial signed permutation) matrices -/

noncomputable def monoM {n : ℕ} (m : (Fin n → Fin n) × (Fin n → ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => if k = m.1 i then (m.2 i : ℝ) else 0

noncomputable def mcomp {n : ℕ} (a b : (Fin n → Fin n) × (Fin n → ℤ)) :
    (Fin n → Fin n) × (Fin n → ℤ) :=
  (fun i => b.1 (a.1 i), fun i => a.2 i * b.2 (a.1 i))

theorem monoM_mul {n : ℕ} (a b : (Fin n → Fin n) × (Fin n → ℤ)) :
    monoM a * monoM b = monoM (mcomp a b) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.1 i)]
  · simp only [monoM, mcomp, if_true]
    split_ifs <;> simp
  · intro l _ hl
    simp only [monoM, if_neg hl, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

noncomputable def cellIdx (a : Fin 8) (f : Fin 3) : Fin 24 :=
  ⟨3 * a.val + f.val, by have := a.isLt; have := f.isLt; omega⟩

theorem cellIdx_iff (k : Fin 24) (a : Fin 8) (f : Fin 3) :
    k = cellIdx a f ↔ (slot k = a ∧ fibre k = f) := by
  have := a.isLt; have := f.isLt; have := k.isLt
  simp only [cellIdx, slot, fibre, Fin.ext_iff]
  omega

noncomputable def krData (p : (Fin 8 → Fin 8) × (Fin 8 → ℤ)) (q : (Fin 3 → Fin 3) × (Fin 3 → ℤ)) :
    (Fin 24 → Fin 24) × (Fin 24 → ℤ) :=
  (fun i => cellIdx (p.1 (slot i)) (q.1 (fibre i)), fun i => p.2 (slot i) * q.2 (fibre i))

theorem kr_monoM (p : (Fin 8 → Fin 8) × (Fin 8 → ℤ)) (q : (Fin 3 → Fin 3) × (Fin 3 → ℤ)) :
    kr (monoM p) (monoM q) = monoM (krData p q) := by
  ext i k
  simp only [kr, monoM, krData]
  by_cases h1 : slot k = p.1 (slot i)
  · by_cases h2 : fibre k = q.1 (fibre i)
    · rw [if_pos h1, if_pos h2, if_pos ((cellIdx_iff _ _ _).2 ⟨h1, h2⟩)]
      exact (Int.cast_mul _ _).symm
    · rw [if_neg h2, mul_zero, if_neg (fun hc => h2 ((cellIdx_iff _ _ _).1 hc).2)]
  · rw [if_neg h1, zero_mul, if_neg (fun hc => h1 ((cellIdx_iff _ _ _).1 hc).1)]

theorem kr_smul_sub (c : ℝ) (A B : Mat8) (D : Mat3) :
    kr (c • (A - B)) D = c • (kr A D - kr B D) := by
  ext i k
  simp only [kr, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem signed_eq_monoM (row : Fin 8 → Fin 8) (sign : Fin 8 → ℝ) (s : Fin 8 → ℤ)
    (h : ∀ a, sign a = (s a : ℝ)) : signedMatrix row sign = monoM (row, s) := by
  ext a b
  simp only [signedMatrix, monoM, h]

/-! ## Literal data as monomial data (transcribed from KWCPhys363, checked below) -/

noncomputable def dNx : (Fin 8 → Fin 8) × (Fin 8 → ℤ) :=
  (![3, 6, 5, 0, 7, 2, 1, 4], ![-1, 1, -1, 1, -1, 1, -1, 1])
noncomputable def dNw : (Fin 8 → Fin 8) × (Fin 8 → ℤ) :=
  (![6, 3, 4, 1, 2, 7, 0, 5], ![-1, -1, 1, 1, -1, -1, 1, 1])
noncomputable def dK0 : (Fin 8 → Fin 8) × (Fin 8 → ℤ) :=
  (![7, 2, 1, 4, 3, 6, 5, 0], ![1, 1, -1, 1, -1, -1, 1, -1])
noncomputable def dK1 : (Fin 8 → Fin 8) × (Fin 8 → ℤ) :=
  (![2, 7, 0, 5, 6, 3, 4, 1], ![-1, 1, 1, 1, 1, -1, -1, -1])
noncomputable def dK2 : (Fin 8 → Fin 8) × (Fin 8 → ℤ) :=
  (![1, 0, 7, 6, 5, 4, 3, 2], ![1, -1, 1, 1, -1, 1, -1, -1])
noncomputable def dI8 : (Fin 8 → Fin 8) × (Fin 8 → ℤ) := (fun a => a, fun _ => 1)
noncomputable def dT : (Fin 3 → Fin 3) × (Fin 3 → ℤ) := (![0, 2, 1], ![0, -1, 1])
noncomputable def dXf : (Fin 3 → Fin 3) × (Fin 3 → ℤ) := (![2, 0, 0], ![1, 0, -1])
noncomputable def dYf : (Fin 3 → Fin 3) × (Fin 3 → ℤ) := (![1, 0, 0], ![-1, 1, 0])
noncomputable def dI3 : (Fin 3 → Fin 3) × (Fin 3 → ℤ) := (fun a => a, fun _ => 1)

theorem Nx_eq : Nx = monoM dNx := by
  unfold Nx dNx
  exact signed_eq_monoM _ _ _ (by intro a; fin_cases a <;> simp)
theorem Nw_eq : Nw = monoM dNw := by
  unfold Nw dNw
  exact signed_eq_monoM _ _ _ (by intro a; fin_cases a <;> simp)
theorem K0_eq : Kmat0 = monoM dK0 := by
  unfold Kmat0 dK0
  exact signed_eq_monoM _ _ _ (by intro a; fin_cases a <;> simp)
theorem K1_eq : Kmat1 = monoM dK1 := by
  unfold Kmat1 dK1
  exact signed_eq_monoM _ _ _ (by intro a; fin_cases a <;> simp)
theorem K2_eq : Kmat2 = monoM dK2 := by
  unfold Kmat2 dK2
  exact signed_eq_monoM _ _ _ (by intro a; fin_cases a <;> simp)

theorem one8_eq : (1 : Matrix (Fin 8) (Fin 8) ℝ) = monoM dI8 := by
  ext a b
  simp only [Matrix.one_apply, monoM, dI8]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg (Ne.symm hab)]
theorem one3_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) = monoM dI3 := by
  ext a b
  simp only [Matrix.one_apply, monoM, dI3]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg (Ne.symm hab)]

theorem adT_eq : adT = monoM dT := by
  ext a b; fin_cases a <;> fin_cases b <;> simp (config := { decide := true }) [adT, monoM, dT]
theorem adXf_eq : adXf = monoM dXf := by
  ext a b; fin_cases a <;> fin_cases b <;> simp (config := { decide := true }) [adXf, monoM, dXf]
theorem adYf_eq : adYf = monoM dYf := by
  ext a b; fin_cases a <;> fin_cases b <;> simp (config := { decide := true }) [adYf, monoM, dYf]

noncomputable def m0 : (Fin 24 → Fin 24) × (Fin 24 → ℤ) := krData dK0 dXf
noncomputable def m1 : (Fin 24 → Fin 24) × (Fin 24 → ℤ) := krData dK1 dYf
noncomputable def m2 : (Fin 24 → Fin 24) × (Fin 24 → ℤ) := krData dK2 dT
noncomputable def mX : (Fin 24 → Fin 24) × (Fin 24 → ℤ) := krData dNx dI3
noncomputable def mY : (Fin 24 → Fin 24) × (Fin 24 → ℤ) := krData dNw dI3
noncomputable def mL : (Fin 24 → Fin 24) × (Fin 24 → ℤ) := krData dI8 dT

theorem K0X_eq : kr Kmat0 adXf = monoM m0 := by rw [K0_eq, adXf_eq, kr_monoM]; rfl
theorem K1Y_eq : kr Kmat1 adYf = monoM m1 := by rw [K1_eq, adYf_eq, kr_monoM]; rfl
theorem K2T_eq : kr Kmat2 adT = monoM m2 := by rw [K2_eq, adT_eq, kr_monoM]; rfl
theorem X_eq : X = monoM mX := by
  rw [show X = kr Nx 1 from rfl, Nx_eq, one3_eq, kr_monoM]; rfl
theorem Y_eq : Y = monoM mY := by
  rw [show Y = kr Nw 1 from rfl, Nw_eq, one3_eq, kr_monoM]; rfl
theorem L_eq : L = monoM mL := by
  rw [show L = kr 1 adT from rfl, one8_eq, adT_eq, kr_monoM]; rfl

/-! ## Integer linear combinations of monomial matrices -/

noncomputable def lcInt : List (ℤ × ((Fin 24 → Fin 24) × (Fin 24 → ℤ))) → Fin 24 → Fin 24 → ℤ
  | [], _, _ => 0
  | (c, m) :: l, i, k => c * (if k = m.1 i then m.2 i else 0) + lcInt l i k

noncomputable def lcMat : List (ℤ × ((Fin 24 → Fin 24) × (Fin 24 → ℤ))) → Mat24
  | [] => 0
  | (c, m) :: l => (c : ℝ) • monoM m + lcMat l

theorem lcMat_apply (l : List (ℤ × ((Fin 24 → Fin 24) × (Fin 24 → ℤ)))) (i k : Fin 24) :
    lcMat l i k = (lcInt l i k : ℝ) := by
  induction l with
  | nil => simp [lcMat, lcInt]
  | cons hd tl ih =>
    obtain ⟨c, m⟩ := hd
    simp only [lcMat, lcInt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, monoM, ih]
    split_ifs <;> push_cast <;> ring

theorem ev_lcMat (l : List (ℤ × ((Fin 24 → Fin 24) × (Fin 24 → ℤ))))
    (h : ∀ i k : Fin 24, grpCls i ≠ grpCls k → lcInt l i k = 0) : EvM (lcMat l) := by
  intro i k hik; rw [lcMat_apply, h i k hik, Int.cast_zero]
theorem od_lcMat (l : List (ℤ × ((Fin 24 → Fin 24) × (Fin 24 → ℤ))))
    (h : ∀ i k : Fin 24, grpCls k ≠ grpPartner (grpCls i) → lcInt l i k = 0) : OdM (lcMat l) := by
  intro i k hik; rw [lcMat_apply, h i k hik, Int.cast_zero]

/-! ## The four NWF237 coefficient matrices are even; L and G are odd -/

theorem ev_C4 : EvM ((kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) +
    (kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) *
      (kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT)) := by
  rw [K0X_eq, K1Y_eq, K2T_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, monoM_mul]
  convert ev_lcMat [(1, m0), (1, m1), (1, m2), (1, mcomp m0 m0), (1, mcomp m0 m1),
    (1, mcomp m0 m2), (1, mcomp m1 m0), (1, mcomp m1 m1), (1, mcomp m1 m2), (1, mcomp m2 m0),
    (1, mcomp m2 m1), (1, mcomp m2 m2)] (by decide +kernel) using 1
  simp only [lcMat]
  push_cast
  module

theorem ev_C2 : EvM ((4 : ℝ) • (kr Kmat0 adXf + kr Kmat1 adYf) +
    (4 : ℝ) • ((kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) * kr Kmat2 adT +
      kr Kmat2 adT * (kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT))) := by
  rw [K0X_eq, K1Y_eq, K2T_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, monoM_mul]
  convert ev_lcMat [(4, m0), (4, m1), (4, mcomp m0 m2), (4, mcomp m1 m2), (4, mcomp m2 m2),
    (4, mcomp m2 m0), (4, mcomp m2 m1), (4, mcomp m2 m2)] (by decide +kernel) using 1
  simp only [lcMat]
  push_cast
  module

theorem ev_C1 : EvM ((-(16 / 3 : ℝ)) • (Y * L) +
    (8 / 3 : ℝ) • (X * (kr Kmat0 adXf + kr Kmat1 adYf)) - (16 / 3 : ℝ) • (X * kr Kmat2 adT) +
    (8 / 3 : ℝ) • (Y * (L * (kr Kmat0 adXf + kr Kmat1 adYf) -
      (kr Kmat0 adXf + kr Kmat1 adYf) * L))) := by
  apply ev_of_smul (c := (3 : ℝ)) (by norm_num)
  rw [X_eq, Y_eq, L_eq, K0X_eq, K1Y_eq, K2T_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, monoM_mul]
  convert ev_lcMat [(-16, mcomp mY mL), (8, mcomp mX m0), (8, mcomp mX m1), (-16, mcomp mX m2),
    (8, mcomp mY (mcomp mL m0)), (8, mcomp mY (mcomp mL m1)), (-8, mcomp mY (mcomp m0 mL)),
    (-8, mcomp mY (mcomp m1 mL))] (by decide +kernel) using 1
  simp only [lcMat]
  push_cast
  module

theorem ev_C0 : EvM ((16 / 3 : ℝ) • kr Kmat2 adT - (16 / 3 : ℝ) • (X * Y * L) +
    (16 : ℝ) • (kr Kmat2 adT * kr Kmat2 adT)) := by
  apply ev_of_smul (c := (3 : ℝ)) (by norm_num)
  rw [X_eq, Y_eq, L_eq, K2T_eq]
  simp only [monoM_mul]
  convert ev_lcMat [(16, m2), (-16, mcomp (mcomp mX mY) mL), (48, mcomp m2 m2)]
    (by decide +kernel) using 1
  simp only [lcMat]
  push_cast
  module

theorem ev_litN (h r : ℝ) : EvM (ZPN209.litN h r) := by
  have hN := CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  dsimp only at hN
  rw [hN]
  exact ev_add (ev_add (ev_add (ev_smul _ ev_C4) (ev_smul _ ev_C2)) (ev_smul _ ev_C1))
    (ev_smul _ ev_C0)

theorem od_L : OdM L := by
  rw [L_eq]
  convert od_lcMat [(1, mL)] (by decide +kernel) using 1
  simp [lcMat]

theorem two_G_eq : (2 : ℝ) • G = lcMat [(1, krData (mcomp dNx dNw) dI3),
    (-1, krData (mcomp dK0 dK1) dI3), (2, mL)] := by
  rw [G_definition, Nx_eq, Nw_eq, K0_eq, K1_eq, monoM_mul, monoM_mul, kr_smul_sub, one3_eq,
    one8_eq, adT_eq, kr_monoM, kr_monoM, kr_monoM]
  simp only [lcMat, mL]
  push_cast
  module

theorem od_G : OdM G := by
  apply od_of_smul (c := (2 : ℝ)) two_ne_zero
  rw [two_G_eq]
  exact od_lcMat _ (by decide +kernel)

theorem ev_GL : EvM (G * L) := od_mul_od od_G od_L
theorem ev_LL : EvM (L * L) := od_mul_od od_L od_L

/-! ## Complex entries of the three numerator matrices -/

theorem lift_mul (A B : Mat24) : CPhysOutputHermitianSymmetries134.lift (A * B) =
    CPhysOutputHermitianSymmetries134.lift A * CPhysOutputHermitianSymmetries134.lift B := by
  unfold CPhysOutputHermitianSymmetries134.lift
  exact Matrix.map_mul

theorem lift_re (A : Mat24) (r q : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift A r q).re = A r q := by
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_re]
theorem lift_im (A : Mat24) (r q : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift A r q).im = (0 : Mat24) r q := by
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_im, Matrix.zero_apply]

/-- The statement's `Gc` (literal body `fun i j => (G i j : ℂ)`), named so it elaborates at Matrix type. -/
noncomputable def GcM : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)

theorem GcM_eq : GcM = CPhysOutputHermitianSymmetries134.lift G := by
  ext i j
  simp only [GcM, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]

theorem m2_eq : Complex.I • ((1 - Complex.I • GcM) * CPhysOutputHermitianSymmetries134.lift L) =
    CPhysOutputHermitianSymmetries134.lift (G * L) +
      Complex.I • CPhysOutputHermitianSymmetries134.lift L := by
  rw [GcM_eq, lift_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  abel

theorem m2_re (r q : Fin 24) :
    ((Complex.I • ((1 - Complex.I • GcM) * CPhysOutputHermitianSymmetries134.lift L)) r q).re =
      (G * L) r q := by
  rw [m2_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  simp

theorem m2_im (r q : Fin 24) :
    ((Complex.I • ((1 - Complex.I • GcM) * CPhysOutputHermitianSymmetries134.lift L)) r q).im =
      L r q := by
  rw [m2_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  simp

theorem m3_re (r q : Fin 24) :
    ((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) r q).re =
      (L * L) r q := by
  rw [← lift_mul]; exact lift_re _ r q
theorem m3_im (r q : Fin 24) :
    ((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) r q).im =
      (0 : Mat24) r q := by
  rw [← lift_mul]; exact lift_im _ r q

theorem literal_numerator_group_support (h r : ℝ) (g : Fin 8) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
      (rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h r))) ∧
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
      (rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))) ∧
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
      (rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)) := by
  intro idx Gc rho
  refine ⟨?_, ?_, ?_⟩
  · exact block_inv (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h r)) (ZPN209.litN h r) 0
      (ev_litN h r) od_zero (lift_re _) (lift_im _) g
  · exact block_inv (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (G * L) L ev_GL od_L m2_re m2_im g
  · exact block_inv (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (L * L) 0 ev_LL od_zero m3_re m3_im g

end CPhysUnit557NumeratorGroupSupport275
