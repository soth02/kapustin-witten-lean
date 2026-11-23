/-
Packet 061, lane A: compact-interval regularity and integrability suppliers.
Continuity of K, V, F and the accepted054 projected integrand on the literal
`Set.Icc a b` (0 < a ≤ b < 1), from coordinatewise continuity of the four profiles
only; t ≠ 0 and s(t) ≠ 0 come from the interval bounds.  V1055 / Td1055 rows are
the accepted Rows057 rfl rows (RegV061 / RegTd061, generated structural terms);
the T1055 factor uses the accepted056 entry family (differentiable ⇒ continuous).
No 055 action is unfolded anywhere in this lane.
-/
import CompactData061
import Rows057
import RegCommon061
import RegV061
import RegTd061
import BoundaryActual056
import ProjectedRegularity054
import PiconeRegularity053

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCompact061

open KWDensity055 KWDensity056 KWDensity057 KWProjector054 KWPicone053 MeasureTheory intervalIntegral

/-- Concatenation transports coordinatewise continuity (defeq through `cat055` at each literal slot). -/
theorem continuousOn_cat061 {a b : ℝ} {u v : ℝ → Fin 24 → ℝ}
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b)) :
    ∀ i : Fin 48, ContinuousOn (fun t => cat055 (u t) (v t) i) (Set.Icc a b) := by
  intro i
  fin_cases i <;> first | exact hu _ | exact hv _

theorem continuousOn_sqNorm061 {a b : ℝ} {w : ℝ → Fin 48 → ℝ}
    (hw : ∀ i, ContinuousOn (fun t => w t i) (Set.Icc a b)) :
    ContinuousOn (fun t => sqNorm054 (w t)) (Set.Icc a b) := by
  simp only [sqNorm054]
  exact continuousOn_finset_sum _ (fun i _ => (hw i).pow 2)

theorem continuousOn_K061 {a b : ℝ} {ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (_hab : a ≤ b) (hb : b < 1)
    (hud : ∀ i, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    ContinuousOn (K061 ud vd) (Set.Icc a b) :=
  (continuousOn_p053 ha hb).mul (continuousOn_sqNorm061 (continuousOn_cat061 hud hvd))

theorem continuousOn_quadV061 {a b : ℝ} {w : ℝ → Fin 48 → ℝ} (ha : 0 < a) (hb : b < 1)
    (hw : ∀ i, ContinuousOn (fun t => w t i) (Set.Icc a b)) :
    ContinuousOn (fun t => quad055 (V1055 t (sCurve061 t)) (w t)) (Set.Icc a b) := by
  simp only [quad055]
  refine continuousOn_finset_sum _ (fun i _ => ?_)
  fin_cases i
  exacts [contV_0 ha hb hw, contV_1 ha hb hw, contV_2 ha hb hw, contV_3 ha hb hw,
    contV_4 ha hb hw, contV_5 ha hb hw, contV_6 ha hb hw, contV_7 ha hb hw,
    contV_8 ha hb hw, contV_9 ha hb hw, contV_10 ha hb hw, contV_11 ha hb hw,
    contV_12 ha hb hw, contV_13 ha hb hw, contV_14 ha hb hw, contV_15 ha hb hw,
    contV_16 ha hb hw, contV_17 ha hb hw, contV_18 ha hb hw, contV_19 ha hb hw,
    contV_20 ha hb hw, contV_21 ha hb hw, contV_22 ha hb hw, contV_23 ha hb hw,
    contV_24 ha hb hw, contV_25 ha hb hw, contV_26 ha hb hw, contV_27 ha hb hw,
    contV_28 ha hb hw, contV_29 ha hb hw, contV_30 ha hb hw, contV_31 ha hb hw,
    contV_32 ha hb hw, contV_33 ha hb hw, contV_34 ha hb hw, contV_35 ha hb hw,
    contV_36 ha hb hw, contV_37 ha hb hw, contV_38 ha hb hw, contV_39 ha hb hw,
    contV_40 ha hb hw, contV_41 ha hb hw, contV_42 ha hb hw, contV_43 ha hb hw,
    contV_44 ha hb hw, contV_45 ha hb hw, contV_46 ha hb hw, contV_47 ha hb hw]

theorem continuousOn_quadTd061 {a b : ℝ} {w : ℝ → Fin 48 → ℝ} (ha : 0 < a) (hb : b < 1)
    (hw : ∀ i, ContinuousOn (fun t => w t i) (Set.Icc a b)) :
    ContinuousOn (fun t => quad055 (Td1055 t (sCurve061 t)) (w t)) (Set.Icc a b) := by
  simp only [quad055]
  refine continuousOn_finset_sum _ (fun i _ => ?_)
  fin_cases i
  exacts [contTd_0 ha hb hw, contTd_1 ha hb hw, contTd_2 ha hb hw, contTd_3 ha hb hw,
    contTd_4 ha hb hw, contTd_5 ha hb hw, contTd_6 ha hb hw, contTd_7 ha hb hw,
    contTd_8 ha hb hw, contTd_9 ha hb hw, contTd_10 ha hb hw, contTd_11 ha hb hw,
    contTd_12 ha hb hw, contTd_13 ha hb hw, contTd_14 ha hb hw, contTd_15 ha hb hw,
    contTd_16 ha hb hw, contTd_17 ha hb hw, contTd_18 ha hb hw, contTd_19 ha hb hw,
    contTd_20 ha hb hw, contTd_21 ha hb hw, contTd_22 ha hb hw, contTd_23 ha hb hw,
    contTd_24 ha hb hw, contTd_25 ha hb hw, contTd_26 ha hb hw, contTd_27 ha hb hw,
    contTd_28 ha hb hw, contTd_29 ha hb hw, contTd_30 ha hb hw, contTd_31 ha hb hw,
    contTd_32 ha hb hw, contTd_33 ha hb hw, contTd_34 ha hb hw, contTd_35 ha hb hw,
    contTd_36 ha hb hw, contTd_37 ha hb hw, contTd_38 ha hb hw, contTd_39 ha hb hw,
    contTd_40 ha hb hw, contTd_41 ha hb hw, contTd_42 ha hb hw, contTd_43 ha hb hw,
    contTd_44 ha hb hw, contTd_45 ha hb hw, contTd_46 ha hb hw, contTd_47 ha hb hw]

theorem continuousOn_V061 {a b : ℝ} {u v : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (_hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b)) :
    ContinuousOn (V061 u v) (Set.Icc a b) :=
  continuousOn_quadV061 ha hb (continuousOn_cat061 hu hv)

/-- Each entry of the accepted056 boundary matrix along the curve is continuous on the
compact interval, because it is differentiable there (accepted `hasDerivAt_T1e056`). -/
theorem continuousOn_T1e061 {a b : ℝ} (ha : 0 < a) (hb : b < 1) (i j : Fin 48) :
    ContinuousOn (fun t => T1e056 t (sCurve061 t) i j) (Set.Icc a b) := by
  intro t ht
  obtain ⟨h0, h1⟩ := mem_Icc_pos ha hb ht
  exact (hasDerivAt_T1e056 t h0 h1 i j).continuousAt.continuousWithinAt

theorem continuousOn_pairT061 {a b : ℝ} {w wd : ℝ → Fin 48 → ℝ} (ha : 0 < a) (hb : b < 1)
    (hw : ∀ i, ContinuousOn (fun t => w t i) (Set.Icc a b))
    (hwd : ∀ i, ContinuousOn (fun t => wd t i) (Set.Icc a b)) :
    ContinuousOn (fun t => pair055 (wd t) (T1055 t (sCurve061 t) (w t))) (Set.Icc a b) := by
  have hfun : (fun t => pair055 (wd t) (T1055 t (sCurve061 t) (w t)))
      = fun t => ∑ i : Fin 48, ∑ j : Fin 48, wd t i * (T1e056 t (sCurve061 t) i j * w t j) := by
    funext t
    rw [pair_bridge056]
    rfl
  rw [hfun]
  refine continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ => ?_))
  exact (hwd i).mul ((continuousOn_T1e061 ha hb i j).mul (hw j))

theorem continuousOn_F061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (_hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    ContinuousOn (F061 u v ud vd) (Set.Icc a b) :=
  (continuousOn_quadTd061 ha hb (continuousOn_cat061 hu hv)).add
    (continuousOn_const.mul
      (continuousOn_pairT061 ha hb (continuousOn_cat061 hu hv) (continuousOn_cat061 hud hvd)))

theorem continuousOn_projected061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (_hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    ContinuousOn (projected061 u v ud vd) (Set.Icc a b) := by
  have hw := continuousOn_cat061 hu hv
  have hwd := continuousOn_cat061 hud hvd
  refine continuousOn_finset_sum _ (fun k _ => continuousOn_finset_sum _ (fun i _ => ?_))
  exact ((continuousOn_p053 ha hb).mul (((continuousOn_project054 k i hwd).sub
      ((continuousOn_alpha053 _ ha hb).mul (continuousOn_project054 k i hw))).pow 2)).add
    ((continuousOn_lambda053 _ ha hb).mul ((continuousOn_project054 k i hw).pow 2))

/-! ### Interval integrability on `a..b` (real Lebesgue volume), from continuity on `Icc a b` -/

theorem intervalIntegrable_K061 {a b : ℝ} {ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hud : ∀ i, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    IntervalIntegrable (K061 ud vd) volume a b :=
  (continuousOn_K061 ha hab hb hud hvd).intervalIntegrable_of_Icc hab

theorem intervalIntegrable_V061 {a b : ℝ} {u v : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b)) :
    IntervalIntegrable (V061 u v) volume a b :=
  (continuousOn_V061 ha hab hb hu hv).intervalIntegrable_of_Icc hab

theorem intervalIntegrable_F061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    IntervalIntegrable (F061 u v ud vd) volume a b :=
  (continuousOn_F061 ha hab hb hu hv hud hvd).intervalIntegrable_of_Icc hab

theorem intervalIntegrable_projected061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    IntervalIntegrable (projected061 u v ud vd) volume a b :=
  (continuousOn_projected061 ha hab hb hu hv hud hvd).intervalIntegrable_of_Icc hab

end KWCompact061

#print axioms KWCompact061.intervalIntegrable_K061
#print axioms KWCompact061.intervalIntegrable_V061
#print axioms KWCompact061.intervalIntegrable_F061
#print axioms KWCompact061.intervalIntegrable_projected061
