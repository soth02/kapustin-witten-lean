/-
Packet 073 -- the parent JOIN.

This module contains the assembly half of `meridian_density073`: given the four
supplier correspondences as explicit hypotheses (lanes A and B), the profile density
`density055` equals the literal physical density `meridian073`.

IMPORTANT SCOPE NOTE.  The frozen plan forbids counting a theorem that ASSUMES the
coefficient equalities as the primary delivery.  `density_join073` is therefore a
CONDITIONAL helper, not the primary event: it isolates the norm/pairing/linearity
half of the argument so that the unconditional `meridian_density073` follows by
instantiation the moment lanes A and B supply their theorems.  Nothing here is
claimed to prove the coefficient maps.
-/
import Interface073

set_option autoImplicit false

namespace KWJoin073

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ### 0. Linearity of `formAct` in the vector argument, in the exact form needed -/

theorem formAct_sub073 (M : Fin 8 → Fin 8 → ℝ) (a b : ValueVec) :
    formAct M (a - b) = formAct M a - formAct M b := by
  funext t
  simp only [formAct_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem formAct_add073 (M : Fin 8 → Fin 8 → ℝ) (a b : ValueVec) :
    formAct M (a + b) = formAct M a + formAct M b := by
  funext t
  simp only [formAct_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem formAct_smul073 (M : Fin 8 → Fin 8 → ℝ) (c : ℝ) (a : ValueVec) :
    formAct M (c • a) = c • formAct M a := by
  funext t
  simp only [formAct_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

/-! ### 1. The two lifted profile vectors are the two physical vectors -/

/-- Hypothesis bundle supplied by lanes A and B (never assumed by the primary theorem). -/
structure Suppliers073 (h s : ℝ) : Prop where
  hA : ∀ x : Fin 24 → ℝ, lift073 (A055 h s x)
        = formAct (K 0) ((-h * s) • lift073 x) + formAct (K 2) ((s ^ 2) • lift073 x)
  hD : ∀ x : Fin 24 → ℝ, lift073 (D055 h s x)
        = s⁻¹ • formAct (K 1) (lift073 (J065 x))
          + h⁻¹ • KWSingular035.M (n073 h s) (lift073 x)
          + KWFull042.R042 (n073 h s) (lift073 x)
  hC : ∀ x : Fin 24 → ℝ, lift073 (Cphi055 h s x) = s⁻¹ • formAct (K 1) (lift073 x)
  hG : ∀ x : Fin 24 → ℝ, lift073 (Gamma055 h s x) = gammaFiber (n073 h s) (lift073 x)

theorem lift_aVec073 {h s : ℝ} (S : Suppliers073 h s) (u v ud : Fin 24 → ℝ) :
    lift073 (aVec055 h s u v ud) = WR073 h s u v ud := by
  have hsplit : lift073 (aVec055 h s u v ud)
      = lift073 (A055 h s ud) + lift073 (D055 h s u) - lift073 (Cphi055 h s v) := by
    funext t
    simp only [aVec055, lift073_apply, PiLp.add_apply, PiLp.sub_apply]
  have hJ : lift073 (fun j => J065 u j - v j) = lift073 (J065 u) - lift073 v :=
    lift073_sub (J065 u) v
  rw [hsplit, S.hA ud, S.hD u, S.hC v, WR073, hJ]
  simp only [smul_sub, formAct_sub073, formAct_smul073]
  abel

theorem lift_bVec073 {h s : ℝ} (S : Suppliers073 h s) (u v vd : Fin 24 → ℝ) :
    lift073 (bVec055 h s u v vd) = WI073 h s u v vd := by
  have hsplit : lift073 (bVec055 h s u v vd)
      = lift073 (A055 h s vd) + lift073 (D055 h s v) + lift073 (Cphi055 h s u) := by
    funext t
    simp only [bVec055, lift073_apply, PiLp.add_apply]
  have hJ : lift073 (fun j => J065 v j + u j) = lift073 (J065 v) + lift073 u :=
    lift073_add (J065 v) u
  rw [hsplit, S.hA vd, S.hD v, S.hC u, WI073, hJ]
  simp only [smul_add, formAct_add073, formAct_smul073]
  abel

/-! ### 2. The conditional density identity -/

theorem density_join073 {h s : ℝ} (S : Suppliers073 h s) (u v ud vd : Fin 24 → ℝ) :
    density055 h s u v ud vd = meridian073 h s u v ud vd := by
  have ha := lift_aVec073 S u v ud
  have hb := lift_bVec073 S u v vd
  rw [density055, meridian073,
    ← lift073_norm_sq (aVec055 h s u v ud), ← lift073_norm_sq (bVec055 h s u v vd),
    pair24055_eq_inner u (Gamma055 h s (aVec055 h s u v ud)),
    pair24055_eq_inner v (Gamma055 h s (bVec055 h s u v vd)),
    S.hG (aVec055 h s u v ud), S.hG (bVec055 h s u v vd), ha, hb,
    real_inner_comm (lift073 u) (gammaFiber (n073 h s) (WR073 h s u v ud)),
    real_inner_comm (lift073 v) (gammaFiber (n073 h s) (WI073 h s u v vd))]

/-! ### 3. The square-root specialization required by the plan

Lanes A and B prove their maps for a general `s` with `0 < s` and `s ^ 2 = 1 - h ^ 2`.
This lemma turns such a generalized supplier into the specialization at
`s = Real.sqrt (1 - h ^ 2)` demanded by the frozen target, so the specialization costs
the primary theorem nothing beyond the supplier maps themselves. -/
theorem suppliers_sqrt073 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (build : ∀ s : ℝ, 0 < s → s ^ 2 = 1 - h ^ 2 → Suppliers073 h s) :
    Suppliers073 h (Real.sqrt (1 - h ^ 2)) := by
  have h1 : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  exact build _ (Real.sqrt_pos.mpr h1) (Real.sq_sqrt h1.le)

/-- The full square-root statement, still conditional on the lane A/B maps.  Replacing
`build` by the compiled suppliers yields the unconditional `meridian_density073`. -/
theorem meridian_density_sqrt073 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (build : ∀ s : ℝ, 0 < s → s ^ 2 = 1 - h ^ 2 → Suppliers073 h s)
    (u v ud vd : Fin 24 → ℝ) :
    density055 h (Real.sqrt (1 - h ^ 2)) u v ud vd
      = meridian073 h (Real.sqrt (1 - h ^ 2)) u v ud vd :=
  density_join073 (suppliers_sqrt073 hh0 hh1 build) u v ud vd

end KWJoin073
