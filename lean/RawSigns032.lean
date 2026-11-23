/-
RawSigns032 — job zero-energy-join-032.  The TWENTY remaining raw contributions: pointwise signs of the
eight scalar blocks (S0, S21, Ap, Am, Bp, Bm, Ga, De) and the two pair blocks (U1, U2) of KWRawInt030 on
0<h<1, transported from the accepted ZeroRaw012 restriction/sign lemmas (sign_E0, sign_E21, sign_A1, sign_A2,
sign_B1, sign_B2, sign_C, sign_D, sign_P1, sign_P2 with restr_* / pairQ_* / M**_P*), then integrated on
`Ioo 0 1` for u and v (integrability from the accepted 031 parent).  No new sign is assumed.
-/
import EnergyRegroup032

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWZeroEnergyJoin032
open Set MeasureTheory
open KWInteger084 KWData086 KWBasis016 KWDerInt029 KWRawInt030 KWZeroRaw012 KWPhysK2096

section pointwise
variable (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ)
include h0 h1

theorem blkS0_nonneg : 0 ≤ blkS0 h z :=
  le_of_le_of_eq (sign_E0 h h0 h1 (sel_s0 z)) (by rw [restr_E0 h h0 h1]; unfold blkS0; ring)
theorem blkS21_nonneg : 0 ≤ blkS21 h z :=
  le_of_le_of_eq (sign_E21 h h0 h1 (sel_s21 z)) (by rw [restr_E21 h h0 h1]; unfold blkS21; ring)
theorem blkAp_nonneg : 0 ≤ blkAp h z :=
  le_of_le_of_eq (sign_A1 h h0 h1 (sel_ap z)) (by rw [restr_A1 h h0 h1]; unfold blkAp; ring)
theorem blkAm_nonneg : 0 ≤ blkAm h z :=
  le_of_le_of_eq (sign_A2 h h0 h1 (sel_am z)) (by rw [restr_A2 h h0 h1]; unfold blkAm; ring)
theorem blkBp_nonneg : 0 ≤ blkBp h z :=
  le_of_le_of_eq (sign_B1 h h0 h1 (sel_bp z)) (by rw [restr_B1 h h0 h1]; unfold blkBp; ring)
theorem blkBm_nonneg : 0 ≤ blkBm h z :=
  le_of_le_of_eq (sign_B2 h h0 h1 (sel_bm z)) (by rw [restr_B2 h h0 h1]; unfold blkBm; ring)
theorem blkGa_nonneg : 0 ≤ blkGa h z :=
  le_of_le_of_eq (sign_C h h0 h1 (sel_ga z)) (by rw [restr_C h h0 h1]; unfold blkGa; ring)
theorem blkDe_nonneg : 0 ≤ blkDe h z :=
  le_of_le_of_eq (sign_D h h0 h1 (sel_de z)) (by rw [restr_D h h0 h1]; unfold blkDe; ring)
theorem blkU1_nonneg : 0 ≤ blkU1 h z :=
  le_of_le_of_eq (sign_P1 h h0 h1 (sel_u1 z) (sel_v1 z))
    (by rw [pairQ_P1, M00_P1 h h0 h1, M01_P1 h h0 h1, M10_P1 h h0 h1, M11_P1 h h0 h1]; unfold blkU1; ring)
theorem blkU2_nonneg : 0 ≤ blkU2 h z :=
  le_of_le_of_eq (sign_P2 h h0 h1 (sel_u2 z) (sel_v2 z))
    (by rw [pairQ_P2, M00_P2 h h0 h1, M01_P2 h h0 h1, M10_P2 h h0 h1, M11_P2 h h0 h1]; unfold blkU2; ring)
end pointwise

/-- Integrated sign of a raw block along a curve, from its pointwise sign on `Ioo 0 1`. -/
theorem raw_integral_nonneg (R : ℝ → (Fin 24 → ℝ) → ℝ) (z : ℝ → Fin 24 → ℝ)
    (hpt : ∀ h : ℝ, 0 < h → h < 1 → ∀ w : Fin 24 → ℝ, 0 ≤ R h w) :
    0 ≤ ∫ h in Ioo (0:ℝ) 1, R h (z h) :=
  setIntegral_nonneg measurableSet_Ioo (fun h hh => hpt h hh.1 hh.2 (z h))

/-- **All twenty raw contributions** (ten blocks × {u, v}) have nonnegative integrals. -/
theorem raw20_all032 (q : Pair084) (r : ℝ) :
    (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkU1 h (uMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkU2 h (uMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkS0 h (uMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkS21 h (uMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkAp h (uMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkAm h (uMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkBp h (uMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkBm h (uMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkGa h (uMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkDe h (uMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkU1 h (vMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkU2 h (vMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkS0 h (vMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkS21 h (vMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkAp h (vMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkAm h (vMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkBp h (vMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkBm h (vMer086 q r h))
    ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkGa h (vMer086 q r h)) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blkDe h (vMer086 q r h)) :=
  ⟨raw_integral_nonneg _ _ (fun h h0 h1 w => blkU1_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkU2_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkS0_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkS21_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkAp_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkAm_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkBp_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkBm_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkGa_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkDe_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkU1_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkU2_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkS0_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkS21_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkAp_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkAm_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkBp_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkBm_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkGa_nonneg h h0 h1 w),
   raw_integral_nonneg _ _ (fun h h0 h1 w => blkDe_nonneg h h0 h1 w)⟩

/-- The 28 derivative Gram block integrals are nonnegative (accepted 029 pointwise sign). -/
theorem der_all_nonneg032 (q : Pair084) (r : ℝ) (b : Fin 14) :
    (0 ≤ ∫ h in Ioo (0:ℝ) 1, blk029 b (uMer086 q r) h) ∧ (0 ≤ ∫ h in Ioo (0:ℝ) 1, blk029 b (vMer086 q r) h) :=
  ⟨setIntegral_nonneg measurableSet_Ioo (fun h hh => blk_nonneg029 b _ hh.1 hh.2),
   setIntegral_nonneg measurableSet_Ioo (fun h hh => blk_nonneg029 b _ hh.1 hh.2)⟩

end KWZeroEnergyJoin032
