/-
Packet 061 -- parent assembly, part 2: the PUBLIC theorems.  Only the interval bounds,
coordinatewise continuity of u v ud vd on Icc a b and the coordinatewise HasDerivAt of u, v
with derivative slots ud, vd remain as premises.  Every integrability premise is discharged by
lane A (`CompactRegularity061`), the same-curve FTC and concatenation derivative by lane B
(`BoundaryIntegral061`), the pointwise algebra by accepted060 and the projected identity by
accepted054 (both inside `DensityIntegral061`).  No assumed density identity, boundary
derivative, integrability, positivity or endpoint cancellation.
-/
import DensityIntegral061
import CompactRegularity061
import BoundaryIntegral061

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCompact061

open KWDensity055 KWProjector054 KWPicone053 MeasureTheory intervalIntegral

/-- Unshifted compact identity: `∫ E = ∫ (K + V) + T(b) - T(a)`. -/
theorem mode_one_unshifted_compact_identity061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i : Fin 24, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i : Fin 24, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i : Fin 24, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i : Fin 24, ContinuousOn (fun t => vd t i) (Set.Icc a b))
    (hdu : ∀ i : Fin 24, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => u r i) (ud t i) t)
    (hdv : ∀ i : Fin 24, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => v r i) (vd t i) t) :
    ∫ t in a..b, E061 u v ud vd t
      = (∫ t in a..b, (K061 ud vd t + V061 u v t)) + (T061 u v b - T061 u v a) :=
  unshifted_of_suppliers061 ha hab hb
    (intervalIntegrable_K061 ha hab hb hud hvd)
    (intervalIntegrable_V061 ha hab hb hu hv)
    (intervalIntegrable_F061 ha hab hb hu hv hud hvd)
    (boundary_integral061_of_integrable ha hab hb hdu hdv
      (intervalIntegrable_F061 ha hab hb hu hv hud hvd))

/-- PRIMARY TARGET.  Shifted compact identity on `[a,b] ⊂ (0,1)`:
`∫ E = ∫ (S + residualForm061 t (w t)) + (B(b) - B(a))`. -/
theorem mode_one_compact_identity061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i : Fin 24, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i : Fin 24, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i : Fin 24, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i : Fin 24, ContinuousOn (fun t => vd t i) (Set.Icc a b))
    (hdu : ∀ i : Fin 24, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => u r i) (ud t i) t)
    (hdv : ∀ i : Fin 24, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => v r i) (vd t i) t) :
    ∫ t in a..b, E061 u v ud vd t
      = (∫ t in a..b, (S061 u v ud vd t + residualForm061 t (wCurve061 u v t)))
        + (B061 u v b - B061 u v a) :=
  shifted_of_suppliers061 ha hab hb
    (continuousOn_cat061 hu hv)
    (continuousOn_cat061 hud hvd)
    (fun i t ht => cat_hasDerivAt061 (fun j => hdu j t ht) (fun j => hdv j t ht) i)
    (intervalIntegrable_K061 ha hab hb hud hvd)
    (intervalIntegrable_V061 ha hab hb hu hv)
    (intervalIntegrable_F061 ha hab hb hu hv hud hvd)
    (intervalIntegrable_projected061 ha hab hb hu hv hud hvd)
    (boundary_integral061_of_integrable ha hab hb hdu hdv
      (intervalIntegrable_F061 ha hab hb hu hv hud hvd))

/-- Integrability of the actual density itself on the compact interval (a supplier for later
endpoint work; not used by the two theorems above). -/
theorem intervalIntegrable_E061 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i : Fin 24, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i : Fin 24, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i : Fin 24, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i : Fin 24, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    IntervalIntegrable (E061 u v ud vd) volume a b := by
  have hKVF : IntervalIntegrable
      (fun t => (K061 ud vd t + V061 u v t) + F061 u v ud vd t) volume a b :=
    ((intervalIntegrable_K061 ha hab hb hud hvd).add (intervalIntegrable_V061 ha hab hb hu hv)).add
      (intervalIntegrable_F061 ha hab hb hu hv hud hvd)
  refine hKVF.congr ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall ?_
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  obtain ⟨h0, h1⟩ := mem_Icc_pos ha hb ⟨ht.1.le, ht.2⟩
  exact (pointwise_E061 h0 h1).symm

end KWCompact061

#print axioms KWCompact061.mode_one_unshifted_compact_identity061
#print axioms KWCompact061.mode_one_compact_identity061
#print axioms KWCompact061.intervalIntegrable_E061
