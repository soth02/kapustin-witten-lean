/-
Packet 061 -- FROZEN shared data for the compact-interval density integration.

Literal abbreviations of the frozen mathematical contract (plan 061), on the
SAME concatenated curves `w(t) = cat055 (u t) (v t)`, `wd(t) = cat055 (ud t) (vd t)`
and the actual curve `s(t) = Real.sqrt (1 - t^2)`.  Nothing is proved here except
the literal coefficient identity `p055 = p053`.  E is the ACTUAL density055 along the
curve; it is never redefined as the intended right-hand side.  All squared norms are
the literal Euclidean sums of `ProjectorData054` / `ModeOneData055`.
-/
import ModeOneData055
import ProjectorData054
import PiconeCoefficients053
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace KWCompact061

open KWDensity055 KWProjector054 KWPicone053

/-- The actual curve `s(t) = sqrt(1 - t^2)`. -/
noncomputable abbrev sCurve061 (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

/-- The concatenated profile curve `w(t) = cat055 (u t) (v t)` (also used for `wd`). -/
noncomputable abbrev wCurve061 (u v : ℝ → Fin 24 → ℝ) (t : ℝ) : Fin 48 → ℝ :=
  cat055 (u t) (v t)

/-- E(t): the ACTUAL accepted density along the curve. -/
noncomputable abbrev E061 (u v ud vd : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  density055 t (sCurve061 t) (u t) (v t) (ud t) (vd t)

/-- K(t) = p055 t * |wd t|^2. -/
noncomputable abbrev K061 (ud vd : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  p055 t * sqNorm054 (wCurve061 ud vd t)

/-- V(t) = quad055 (V1055 t (s t)) (w t). -/
noncomputable abbrev V061 (u v : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  quad055 (V1055 t (sCurve061 t)) (wCurve061 u v t)

/-- T(t) = quad055 (T1055 t (s t)) (w t), the boundary form. -/
noncomputable abbrev T061 (u v : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  quad055 (T1055 t (sCurve061 t)) (wCurve061 u v t)

/-- F(t) = quad055 (Td1055 t (s t)) (w t) + 2 * pair055 (wd t) (T1055 t (s t) (w t)),
the accepted derivative of T along the curve. -/
noncomputable abbrev F061 (u v ud vd : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  quad055 (Td1055 t (sCurve061 t)) (wCurve061 u v t)
    + 2 * pair055 (wCurve061 ud vd t) (T1055 t (sCurve061 t) (wCurve061 u v t))

/-- S(t): the projected squares. -/
noncomputable abbrev S061 (u v ud vd : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 48,
    p053 t * (project054 k (wCurve061 ud vd t) i
      - alpha053 ((k : ℕ) : ℝ) t * project054 k (wCurve061 u v t) i) ^ 2

/-- The shifted residual quadratic form at height t on an arbitrary vector x. -/
noncomputable abbrev residualForm061 (t : ℝ) (x : Fin 48 → ℝ) : ℝ :=
  quad055 (V1055 t (sCurve061 t)) x
    + ∑ k : Fin 3, lambda053 ((k : ℕ) : ℝ) t * sqNorm054 (project054 k x)

/-- The projected integrand of accepted054 (S plus the lambda squares, unregrouped). -/
noncomputable abbrev projected061 (u v ud vd : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 48,
    (p053 t * (project054 k (wCurve061 ud vd t) i
        - alpha053 ((k : ℕ) : ℝ) t * project054 k (wCurve061 u v t) i) ^ 2
      + lambda053 ((k : ℕ) : ℝ) t * (project054 k (wCurve061 u v t) i) ^ 2)

/-- B(t) = T(t) + sum_k beta_k(t) |P_k w(t)|^2, the combined boundary term. -/
noncomputable abbrev B061 (u v : ℝ → Fin 24 → ℝ) (t : ℝ) : ℝ :=
  T061 u v t + ∑ k : Fin 3, beta053 ((k : ℕ) : ℝ) t * sqNorm054 (project054 k (wCurve061 u v t))

/-- The two accepted weights are the same literal `1 - h^2`. -/
theorem p055_eq_p053 : p055 = p053 := rfl

theorem p055_apply_eq_p053 (t : ℝ) : p055 t = p053 t := rfl

/-- Interior facts on the compact interval, from its bounds only. -/
theorem sCurve061_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < sCurve061 t :=
  Real.sqrt_pos.2 (by nlinarith)

theorem sCurve061_sq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : sCurve061 t ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem sCurve061_ne_zero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : sCurve061 t ≠ 0 :=
  (sCurve061_pos h0 h1).ne'

theorem mem_Icc_pos {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Set.Icc a b) :
    0 < t ∧ t < 1 :=
  ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩

end KWCompact061

#print axioms KWCompact061.p055_eq_p053
#print axioms KWCompact061.sCurve061_sq
