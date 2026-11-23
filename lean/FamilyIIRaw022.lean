/-
  Job zero-familyii-raw-interface-022 -- OWNED PRIMARY MODULE.
  Target card Z0-DEC-R-II-Lean: the eighteen family-II RAW restriction entries.

  Primary event (frozen plan): for the literal accepted family-II column triples
  colT = (e3, e9, e17 - e19) and colTp = (e6, e12, e16 + e20) of ZeroFamilyII013,
  and the literal derivative-defined R096 pairing B012 of ZeroRaw012, prove on
  0 < h < 1 that

      B012 h (colT  a) (colT  b) = N022  h a b     and
      B012 h (colTp a) (colTp b) = Np022 h a b

  for ALL a b : Fin 3, where N022/Np022 are DEFINED from the plan's displayed
  formulas (never as the restriction itself), and Np022 differs from N022 in
  exactly the (0,2) and (2,0) entries (+4h instead of -4h).

  Route: exact reuse of the accepted SCALED identities ST00..ST22 / SP00..SP22 of
  ZeroFamilyII013, which state  w * (Mres c h a b + 2 * G013 a b) = <rhs>  with
  w = h^2 * (sq096 h)^2.  We prove w <> 0 on the domain, cancel w, and subtract
  2 * G013 with G013 = diag(1,1,2).  No table is regenerated and no accepted
  physical entry is re-derived.

  NOTE ON SIGN: the accepted ST*/SP* identities are SHIFTED (they carry +2G).
  Raw positivity is NOT inferred from the accepted shifted sign anywhere here.
-/
import ZeroFamilyII013
import ZeroRaw012

set_option autoImplicit false

namespace KWFamilyIIRaw022

open KWZeroRaw012 KWZeroFamilyII013 KWPhysK2096

/-! ### Mres-to-B012 transport -/

/-- `B012 h c d = Σ i, Σ j, c i * R096 h i j * d j` (ZeroRaw012) and
`Mres c h a b = Σ i, Σ j, c a i * R096 h i j * c b j` (ZeroFamilyII013) are the
SAME literal finite double contraction of the same actual `R096`, so the
transport is definitional; no finite-sum ring bridge is required. -/
theorem transport_T (h : ℝ) (a b : Fin 3) :
    B012 h (colT a) (colT b) = Mres colT h a b := rfl

theorem transport_Tp (h : ℝ) (a b : Fin 3) :
    B012 h (colTp a) (colTp b) = Mres colTp h a b := rfl

/-! ### Cancelling the accepted weight `w = h^2 * s^2` -/

/-- The accepted scaling weight is nonzero on the open domain. -/
theorem w_ne022 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (1 - h ^ 2) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (ne_of_gt h0)) (one_sub_ne013 h0 h1)

/-- `s^3 = (1 - h^2) * s` on the curve; used for the two `(1,2)/(2,1)` entries. -/
theorem s_cube022 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    (sq096 h) ^ 3 = (1 - h ^ 2) * sq096 h := by
  rw [pow_succ, s_sq013 h0 h1]

/-- Unscale one accepted shifted identity: divide by `w` and subtract `2g`. -/
theorem unscale022 {h M g rhs : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (key : h ^ 2 * (sq096 h) ^ 2 * (M + 2 * g) = rhs) :
    M = rhs / (h ^ 2 * (1 - h ^ 2)) - 2 * g := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  rw [s_sq013 h0 h1] at key
  field_simp
  linear_combination key

/-! ### The two raw target matrices, DEFINED from the displayed formulas -/

/-- `N` from the frozen plan's displayed formulas (p = 1 - h^2, s = sq096 h):
`[[2p/h^2, 0, -4h], [0, (2-3h^2+2h^4)/(h^2 p), 4s(1+h^2)/h^2], [-4h, 4s(1+h^2)/h^2, 8/h^2]]`.
This is a DEFINITION, not the restriction. -/
noncomputable def N022 (h : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![ ![ 2 * (1 - h ^ 2) / h ^ 2, 0, -4 * h ],
     ![ 0, (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2)),
        4 * sq096 h * (1 + h ^ 2) / h ^ 2 ],
     ![ -4 * h, 4 * sq096 h * (1 + h ^ 2) / h ^ 2, 8 / h ^ 2 ] ]

/-- `N'` = `N` with ONLY the (0,2) and (2,0) entries replaced by `+4h`. -/
noncomputable def Np022 (h : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![ ![ 2 * (1 - h ^ 2) / h ^ 2, 0, 4 * h ],
     ![ 0, (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2)),
        4 * sq096 h * (1 + h ^ 2) / h ^ 2 ],
     ![ 4 * h, 4 * sq096 h * (1 + h ^ 2) / h ^ 2, 8 / h ^ 2 ] ]

/-! ### Entry lemmas (all `rfl`) -/

theorem N022_00 (h : ℝ) : N022 h 0 0 = 2 * (1 - h ^ 2) / h ^ 2 := rfl
theorem N022_01 (h : ℝ) : N022 h 0 1 = 0 := rfl
theorem N022_02 (h : ℝ) : N022 h 0 2 = -4 * h := rfl
theorem N022_10 (h : ℝ) : N022 h 1 0 = 0 := rfl
theorem N022_11 (h : ℝ) : N022 h 1 1 = (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2)) := rfl
theorem N022_12 (h : ℝ) : N022 h 1 2 = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := rfl
theorem N022_20 (h : ℝ) : N022 h 2 0 = -4 * h := rfl
theorem N022_21 (h : ℝ) : N022 h 2 1 = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := rfl
theorem N022_22 (h : ℝ) : N022 h 2 2 = 8 / h ^ 2 := rfl

theorem Np022_00 (h : ℝ) : Np022 h 0 0 = 2 * (1 - h ^ 2) / h ^ 2 := rfl
theorem Np022_01 (h : ℝ) : Np022 h 0 1 = 0 := rfl
theorem Np022_02 (h : ℝ) : Np022 h 0 2 = 4 * h := rfl
theorem Np022_10 (h : ℝ) : Np022 h 1 0 = 0 := rfl
theorem Np022_11 (h : ℝ) : Np022 h 1 1 = (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2)) := rfl
theorem Np022_12 (h : ℝ) : Np022 h 1 2 = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := rfl
theorem Np022_20 (h : ℝ) : Np022 h 2 0 = 4 * h := rfl
theorem Np022_21 (h : ℝ) : Np022 h 2 1 = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := rfl
theorem Np022_22 (h : ℝ) : Np022 h 2 2 = 8 / h ^ 2 := rfl

/-! ### The eighteen raw entries -/

theorem raw_T_00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 0) (colT 0) = N022 h 0 0 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST00 h h0 h1
  rw [Gv00] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_00]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 0) (colT 1) = N022 h 0 1 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST01 h h0 h1
  rw [Gv01] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_01]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 0) (colT 2) = N022 h 0 2 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST02 h h0 h1
  rw [Gv02] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_02]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 1) (colT 0) = N022 h 1 0 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST10 h h0 h1
  rw [Gv10] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_10]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 1) (colT 1) = N022 h 1 1 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST11 h h0 h1
  rw [Gv11] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_11]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 1) (colT 2) = N022 h 1 2 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST12 h h0 h1
  rw [Gv12] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_12]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 2) (colT 0) = N022 h 2 0 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST20 h h0 h1
  rw [Gv20] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_20]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 2) (colT 1) = N022 h 2 1 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST21 h h0 h1
  rw [Gv21] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_21]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_T_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colT 2) (colT 2) = N022 h 2 2 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := ST22 h h0 h1
  rw [Gv22] at key
  have hM := unscale022 h0 h1 key
  rw [transport_T, hM, N022_22]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 0) (colTp 0) = Np022 h 0 0 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP00 h h0 h1
  rw [Gv00] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_00]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 0) (colTp 1) = Np022 h 0 1 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP01 h h0 h1
  rw [Gv01] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_01]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 0) (colTp 2) = Np022 h 0 2 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP02 h h0 h1
  rw [Gv02] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_02]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 1) (colTp 0) = Np022 h 1 0 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP10 h h0 h1
  rw [Gv10] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_10]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 1) (colTp 1) = Np022 h 1 1 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP11 h h0 h1
  rw [Gv11] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_11]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 1) (colTp 2) = Np022 h 1 2 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP12 h h0 h1
  rw [Gv12] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_12]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 2) (colTp 0) = Np022 h 2 0 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP20 h h0 h1
  rw [Gv20] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_20]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 2) (colTp 1) = Np022 h 2 1 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP21 h h0 h1
  rw [Gv21] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_21]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem raw_Tp_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colTp 2) (colTp 2) = Np022 h 2 2 := by
  have hh : (h : ℝ) ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := one_sub_ne013 h0 h1
  have key := SP22 h h0 h1
  rw [Gv22] at key
  have hM := unscale022 h0 h1 key
  rw [transport_Tp, hM, Np022_22]
  try rw [s_sq013 h0 h1]
  try rw [s_cube022 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-! ### One indexed conjunction over every ordered slot -/

/-- **Complete family-II raw restriction interface.**  For every ordered index
pair `(a,b)` of both literal three-column family-II triples, the ACTUAL
derivative-defined pairing `B012` of `R096` equals the DEFINED raw target.
All eighteen ordered slots are exported by this single statement. -/
theorem familyII_raw_entries022 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 3) :
    B012 h (colT a) (colT b) = N022 h a b ∧
      B012 h (colTp a) (colTp b) = Np022 h a b := by
  fin_cases a <;> fin_cases b
  · exact ⟨raw_T_00 h h0 h1, raw_Tp_00 h h0 h1⟩
  · exact ⟨raw_T_01 h h0 h1, raw_Tp_01 h h0 h1⟩
  · exact ⟨raw_T_02 h h0 h1, raw_Tp_02 h h0 h1⟩
  · exact ⟨raw_T_10 h h0 h1, raw_Tp_10 h h0 h1⟩
  · exact ⟨raw_T_11 h h0 h1, raw_Tp_11 h h0 h1⟩
  · exact ⟨raw_T_12 h h0 h1, raw_Tp_12 h h0 h1⟩
  · exact ⟨raw_T_20 h h0 h1, raw_Tp_20 h h0 h1⟩
  · exact ⟨raw_T_21 h h0 h1, raw_Tp_21 h h0 h1⟩
  · exact ⟨raw_T_22 h h0 h1, raw_Tp_22 h h0 h1⟩

/-! ### Sign witness: the two (0,2) entries really are opposite -/

theorem raw_T_02_at_35 : B012 (3 / 5 : ℝ) (colT 0) (colT 2) = -(12 / 5 : ℝ) := by
  rw [raw_T_02 (3 / 5 : ℝ) (by norm_num) (by norm_num), N022_02]; norm_num

theorem raw_Tp_02_at_35 : B012 (3 / 5 : ℝ) (colTp 0) (colTp 2) = (12 / 5 : ℝ) := by
  rw [raw_Tp_02 (3 / 5 : ℝ) (by norm_num) (by norm_num), Np022_02]; norm_num

/-- Non-vacuity / sign discriminator: the `N'` (0,2) sign is NOT free. -/
theorem raw_02_signs_differ022 :
    B012 (3 / 5 : ℝ) (colT 0) (colT 2) ≠ B012 (3 / 5 : ℝ) (colTp 0) (colTp 2) := by
  rw [raw_T_02_at_35, raw_Tp_02_at_35]; norm_num

end KWFamilyIIRaw022
