/-
Packet 054 -- the PROJECTED derivative-energy identity for the actual
accepted052 mode-one projectors.

This transports the accepted `KWPicone053.sector_compact_identity053` through the
concrete family `P0, P1, P2` of `ProjectorData054`.  It is NOT the full mode-one
density identity: the original potential `V1`, the total-derivative term `T1`, the
singular endpoint limits and the matrix positivity certificate are all still
missing (see FORMALIZATION-MAP054.md).  What it does say is that on a compact
`[a,b] ⊂ (0,1)` the literal Euclidean derivative energy of a 48-component profile
equals a sum of squares plus potential terms plus endpoint values, organised by
the three actual angular sectors.
-/
import ProjectedRegularity054
import PiconeIntegral053

set_option autoImplicit false

namespace KWProjector054

open MeasureTheory intervalIntegral KWPicone053

theorem projected_compact_identity054 {a b : ℝ} {w wd : ℝ → Fin 48 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hw : ∀ i : Fin 48, ContinuousOn (fun t => w t i) (Set.Icc a b))
    (hwd : ∀ i : Fin 48, ContinuousOn (fun t => wd t i) (Set.Icc a b))
    (hderiv : ∀ i : Fin 48, ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => w s i) (wd t i) t) :
    (∫ t in a..b, p053 t * sqNorm054 (wd t))
      = (∫ t in a..b, ∑ k : Fin 3, ∑ i : Fin 48,
            (p053 t * (project054 k (wd t) i - alpha053 ((k : ℕ) : ℝ) t * project054 k (w t) i) ^ 2
              + lambda053 ((k : ℕ) : ℝ) t * (project054 k (w t) i) ^ 2))
        + ∑ k : Fin 3,
            (beta053 ((k : ℕ) : ℝ) b * sqNorm054 (project054 k (w b))
              - beta053 ((k : ℕ) : ℝ) a * sqNorm054 (project054 k (w a))) := by
  have key := KWPicone053.sector_compact_identity053 (a := a) (b := b)
    (z := fun k i t => project054 k (w t) i)
    (zd := fun k i t => project054 k (wd t) i)
    ha hab hb
    (fun k i => continuousOn_project054 k i hw)
    (fun k i => continuousOn_project054 k i hwd)
    (fun k i t ht => hasDerivAt_project054 k i (fun j => hderiv j t ht))
  have hlhs : (fun t => p053 t * sqNorm054 (wd t))
      = fun t => ∑ k : Fin 3, ∑ i : Fin 48, p053 t * (project054 k (wd t) i) ^ 2 := by
    funext t
    rw [← parseval054 (wd t)]
    simp only [sqNorm054, Finset.mul_sum]
  have hbnd : (∑ k : Fin 3, ∑ i : Fin 48,
      (beta053 ((k : ℕ) : ℝ) b * (project054 k (w b) i) ^ 2
        - beta053 ((k : ℕ) : ℝ) a * (project054 k (w a) i) ^ 2))
      = ∑ k : Fin 3, (beta053 ((k : ℕ) : ℝ) b * sqNorm054 (project054 k (w b))
          - beta053 ((k : ℕ) : ℝ) a * sqNorm054 (project054 k (w a))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sqNorm054, Finset.mul_sum]
    exact Finset.sum_sub_distrib
  rw [hlhs, key, hbnd]

end KWProjector054

#print axioms KWProjector054.projected_compact_identity054
