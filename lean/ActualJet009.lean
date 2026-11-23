/-
Branch actual-density-jet-009 -- ACTUAL specialization of the universal jet.
No structural premise (no B symmetry, no X/Z skewness) is supplied or used:
`Z096 - Z096ᵀ` is retained verbatim.
-/
import UniversalJet009

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWJet009

open Finset
open KWDensity055 KWPhysK2096 KWProfileData090 KWData086 KWInteger084

theorem aVec090_eq (m : ℤ) (h s : ℝ) (u v ud : Fin 24 → ℝ) : aVec090 m h s u v ud
    = fun i => A055 h s ud i + D055 h s u i - (m : ℝ) * Cphi055 h s v i := rfl

theorem bVec090_eq (m : ℤ) (h s : ℝ) (u v vd : Fin 24 → ℝ) : bVec090 m h s u v vd
    = fun i => A055 h s vd i + D055 h s v i + (m : ℝ) * Cphi055 h s u i := rfl

/-- The five derived 096 blocks ARE the abstract blocks of the universal lemma. -/
theorem B096_eq009 (h : ℝ) : B096 h = BM009 (matA096 h) (matD096 h) (matG096 h) := rfl
theorem H096_eq009 (h : ℝ) : H096 h = HM009 (matD096 h) (matG096 h) := rfl
theorem X096_eq009 (h : ℝ) : X096 h = XM009 (matA096 h) (matC096 h) := rfl
theorem Y096_eq009 (h : ℝ) : Y096 h = YM009 (matD096 h) (matC096 h) := rfl
theorem Z096_eq009 (h : ℝ) : Z096 h = ZM009 (matC096 h) (matG096 h) := rfl

/-- The actual `density090` is the abstract density of the four actual matrices. -/
theorem density090_to_densM009 (m : ℤ) (h s : ℝ) (hs : s = sq096 h) (u v ud vd : Fin 24 → ℝ) :
    density090 m h s u v ud vd
      = densM009 (m : ℝ) (matA096 h) (matD096 h) (matC096 h) (matG096 h) u v ud vd := by
  have ha : ∀ (x : Fin 24 → ℝ) (i : Fin 24), A055 h s x i = apv009 (matA096 h) x i :=
    fun x i => A_action009 h s hs x i
  have hd : ∀ (x : Fin 24 → ℝ) (i : Fin 24), D055 h s x i = apv009 (matD096 h) x i :=
    fun x i => D_action009 h s hs x i
  have hc : ∀ (x : Fin 24 → ℝ) (i : Fin 24), Cphi055 h s x i = apv009 (matC096 h) x i :=
    fun x i => C_action009 h s hs x i
  have hg : ∀ (x : Fin 24 → ℝ) (i : Fin 24), Gamma055 h s x i = apv009 (matG096 h) x i :=
    fun x i => G_action009 h s hs x i
  simp only [density090, aVec090_eq, bVec090_eq, pair24055, densM009, avM009_eq, bvM009_eq,
    ha, hd, hc, hg]

/-- **Child J, actual form.**  No supplied action/Gram/symmetry premise. -/
theorem actual_density_jet009 (m : ℤ) (h s : ℝ) (hh : 0 < h) (hh1 : h < 1) (hs : s = sq096 h)
    (u v ud vd : Fin 24 → ℝ) :
    density090 m h s u v ud vd
      =
      p096 h * ((∑ i : Fin 24, ud i ^ 2) + (∑ i : Fin 24, vd i ^ 2))
        + Q009 u (H096 h) u + Q009 v (H096 h) v
        + (m : ℝ) ^ 2 / p096 h * mass009 u v
        + 2 * (m : ℝ) * Q009 v (subm009 (Y096 h) (tr009 (Y096 h))) u
        + (m : ℝ) * Q009 v (subm009 (Z096 h) (tr009 (Z096 h))) u
        + 2 * Q009 ud (B096 h) u + 2 * Q009 vd (B096 h) v
        + 2 * (m : ℝ) * (Q009 vd (X096 h) u - Q009 ud (X096 h) v) := by
  rw [density090_to_densM009 m h s hs u v ud vd,
    universal_jet009 (m : ℝ) (p096 h) (matA096 h) (matD096 h) (matC096 h) (matG096 h)
      (A_gram009 h hh hh1) (C_gram009 h hh hh1) u v ud vd,
    B096_eq009, H096_eq009, X096_eq009, Y096_eq009, Z096_eq009]

/-- **Child J, literal profile specialization** for the PairCore084 consumer. -/
theorem actual_profile_jet009 (m : ℤ) (q : Pair084) (r h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    profileDensity090 m q r h
      =
      p096 h * ((∑ i : Fin 24, (du086 q r h) i ^ 2) + (∑ i : Fin 24, (dv086 q r h) i ^ 2))
        + Q009 (uMer086 q r h) (H096 h) (uMer086 q r h) + Q009 (vMer086 q r h) (H096 h) (vMer086 q r h)
        + (m : ℝ) ^ 2 / p096 h * mass009 (uMer086 q r h) (vMer086 q r h)
        + 2 * (m : ℝ) * Q009 (vMer086 q r h) (subm009 (Y096 h) (tr009 (Y096 h))) (uMer086 q r h)
        + (m : ℝ) * Q009 (vMer086 q r h) (subm009 (Z096 h) (tr009 (Z096 h))) (uMer086 q r h)
        + 2 * Q009 (du086 q r h) (B096 h) (uMer086 q r h) + 2 * Q009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + 2 * (m : ℝ) * (Q009 (dv086 q r h) (X096 h) (uMer086 q r h) - Q009 (du086 q r h) (X096 h) (vMer086 q r h)) := by
  rw [profileDensity090]
  exact actual_density_jet009 m h (sq096 h) hh hh1 rfl _ _ _ _

end KWJet009
