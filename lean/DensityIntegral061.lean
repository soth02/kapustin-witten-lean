/-
Packet 061 -- parent assembly, part 1: the pointwise curve identity from accepted060 and
the two integration assemblies with EXPLICIT supplier premises (integrability, same-curve
FTC, projected regularity).  The public theorems with only interval/continuity/derivative
premises are in ShiftedDensity061, which discharges every premise below with the lane
A/B suppliers.  Nothing here assumes a density identity, a T derivative, positivity or an
endpoint limit.
-/
import CompactData061
import DensityAlgebra060
import ProjectedPicone054

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCompact061

open KWDensity055 KWProjector054 KWPicone053 MeasureTheory intervalIntegral

/-- Accepted060 along the actual curve: `E = K + V + F` at every interior height. -/
theorem pointwise_E061 {u v ud vd : ℝ → Fin 24 → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    E061 u v ud vd t = K061 ud vd t + V061 u v t + F061 u v ud vd t := by
  have key := KWBlocks060.mode_one_density_algebra060 t (sCurve061 t) h0 h1
    (sCurve061_pos h0 h1) (sCurve061_sq h0 h1) (u t) (v t) (ud t) (vd t)
  unfold E061 K061 V061 F061 wCurve061
  rw [key]
  ring

/-- Unshifted assembly with explicit integrability and FTC premises. -/
theorem unshifted_of_suppliers061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hK : IntervalIntegrable (K061 ud vd) volume a b)
    (hV : IntervalIntegrable (V061 u v) volume a b)
    (hF : IntervalIntegrable (F061 u v ud vd) volume a b)
    (hFTC : ∫ t in a..b, F061 u v ud vd t = T061 u v b - T061 u v a) :
    ∫ t in a..b, E061 u v ud vd t
      = (∫ t in a..b, (K061 ud vd t + V061 u v t)) + (T061 u v b - T061 u v a) := by
  have hE : ∫ t in a..b, E061 u v ud vd t
      = ∫ t in a..b, ((K061 ud vd t + V061 u v t) + F061 u v ud vd t) := by
    refine integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨h0, h1⟩ := mem_Icc_pos ha hb ht
    exact pointwise_E061 h0 h1
  rw [hE, integral_add (hK.add hV) hF, hFTC]

/-- The finite regrouping of the accepted054 integrand plus V into S plus the residual form. -/
theorem regroup061 (u v ud vd : ℝ → Fin 24 → ℝ) (t : ℝ) :
    projected061 u v ud vd t + V061 u v t
      = S061 u v ud vd t + residualForm061 t (wCurve061 u v t) := by
  unfold projected061 S061 residualForm061 V061
  simp only [sqNorm054, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Shifted assembly with explicit supplier premises (projected regularity for accepted054,
integrability of K, V, F and the projected integrand, and the same-curve FTC). -/
theorem shifted_of_suppliers061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hw : ∀ i : Fin 48, ContinuousOn (fun t => wCurve061 u v t i) (Set.Icc a b))
    (hwd : ∀ i : Fin 48, ContinuousOn (fun t => wCurve061 ud vd t i) (Set.Icc a b))
    (hderiv : ∀ i : Fin 48, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => wCurve061 u v s i) (wCurve061 ud vd t i) t)
    (hK : IntervalIntegrable (K061 ud vd) volume a b)
    (hV : IntervalIntegrable (V061 u v) volume a b)
    (hF : IntervalIntegrable (F061 u v ud vd) volume a b)
    (hproj : IntervalIntegrable (projected061 u v ud vd) volume a b)
    (hFTC : ∫ t in a..b, F061 u v ud vd t = T061 u v b - T061 u v a) :
    ∫ t in a..b, E061 u v ud vd t
      = (∫ t in a..b, (S061 u v ud vd t + residualForm061 t (wCurve061 u v t)))
        + (B061 u v b - B061 u v a) := by
  have h1 := unshifted_of_suppliers061 ha hab hb hK hV hF hFTC
  have h054 := KWProjector054.projected_compact_identity054 (w := wCurve061 u v)
    (wd := wCurve061 ud vd) ha hab hb hw hwd hderiv
  have hK' : ∫ t in a..b, K061 ud vd t
      = ∫ t in a..b, p053 t * sqNorm054 (wCurve061 ud vd t) := rfl
  have hsplit : ∫ t in a..b, (K061 ud vd t + V061 u v t)
      = (∫ t in a..b, K061 ud vd t) + ∫ t in a..b, V061 u v t := integral_add hK hV
  have hcomb : (∫ t in a..b, projected061 u v ud vd t) + ∫ t in a..b, V061 u v t
      = ∫ t in a..b, (S061 u v ud vd t + residualForm061 t (wCurve061 u v t)) := by
    rw [← integral_add hproj hV]
    exact integral_congr fun t _ => regroup061 u v ud vd t
  rw [h1, hsplit, hK', h054, ← hcomb]
  unfold B061
  rw [Finset.sum_sub_distrib]
  ring

end KWCompact061

#print axioms KWCompact061.pointwise_E061
#print axioms KWCompact061.unshifted_of_suppliers061
#print axioms KWCompact061.shifted_of_suppliers061
