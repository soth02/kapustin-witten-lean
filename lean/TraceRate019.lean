/-
Branch zero-passage-chart-repair-019 — module 1 (the minute-12 N-seam gate).

The previously unattempted seam: the ACTUAL 015 chart coordinate at chart origin
`t = 0` is the LITERAL 070 pole coordinate `X070 ... northPole019`, for BOTH the
real and the imaginary half, and the actual raw meridian profile converges to it
along the pole endpoint filter `nhdsWithin 1 (Iio 1)`.

`capPoint070 r (0,0)` is the explicit definition at `(0,0)`; the only analytic
input is `Real.sqrt_one`, and the radius `r` and the slot indexing `slot070` are
the identical ones used by `chart015`.  Nothing here assumes a pole-zero rate,
integrability, decomposition or sign premise.
-/
import BoundsConsumer015

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPassage019

open Set Filter Topology
open KWBounds015 KWInteger084 KWData086

/-! ### 0. The literal north pole of the cap chart. -/

/-- The north pole unit vector `(0,0,1)`: the image of the chart origin. -/
def northPole019 : Fin 3 → ℝ := ![0, 0, 1]

theorem sqrt_origin019 :
    Real.sqrt (1 - ((0:ℝ), (0:ℝ)).1 ^ 2 - ((0:ℝ), (0:ℝ)).2 ^ 2) = 1 := by
  rw [show (1:ℝ) - ((0:ℝ), (0:ℝ)).1 ^ 2 - ((0:ℝ), (0:ℝ)).2 ^ 2 = 1 by norm_num,
    Real.sqrt_one]

/-! ### 1. THE MINUTE-12 GATE, part A — the chart origin IS the pole point. -/

/-- The explicit cap point at the chart origin is the radius-`r` north pole. -/
theorem capPoint_origin019 (r : ℝ) :
    KWTracePole070.capPoint070 r (0, 0) = fun i => r * northPole019 i := by
  have hv : (![((0:ℝ), (0:ℝ)).1, ((0:ℝ), (0:ℝ)).2,
      Real.sqrt (1 - ((0:ℝ), (0:ℝ)).1 ^ 2 - ((0:ℝ), (0:ℝ)).2 ^ 2)] : Fin 3 → ℝ)
      = northPole019 := by
    conv_lhs => rw [sqrt_origin019]
    rfl
  exact funext (fun i => congrArg (fun v : Fin 3 → ℝ => r * v i) hv)

/-- **Gate A (real half).**  The actual 015 chart coordinate at chart origin is
the literal 070 pole coordinate, same radius and same `slot070` indexing. -/
theorem chart_origin_re019 (q : Pair084) (r : ℝ) (j : Fin 24) :
    chart015 q r (Sum.inl j) 0 = (KWActual070.X070 q.1 q.2 r northPole019 j).re := by
  show (KWTracePole070.poleChart070 q.1 q.2 r ((0:ℝ), (0:ℝ)) j).re = _
  rw [KWTracePole070.poleChart070_eq070, capPoint_origin019]
  rfl

/-- **Gate A (imaginary half).**  The same identity on the imaginary half. -/
theorem chart_origin_im019 (q : Pair084) (r : ℝ) (j : Fin 24) :
    chart015 q r (Sum.inr j) 0 = (KWActual070.X070 q.1 q.2 r northPole019 j).im := by
  show (KWTracePole070.poleChart070 q.1 q.2 r ((0:ℝ), (0:ℝ)) j).im = _
  rw [KWTracePole070.poleChart070_eq070, capPoint_origin019]
  rfl

/-! ### 2. THE MINUTE-12 GATE, part B — one actual trace-limit specialization. -/

/-- The curve parameter `s = sqrt(1-h^2)` runs to the chart origin at the pole
endpoint `h -> 1^-`. -/
theorem sqrt_tendsto_zero019 :
    Tendsto (fun h : ℝ => Real.sqrt (1 - h ^ 2)) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  have hc : Continuous (fun h : ℝ => Real.sqrt (1 - h ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have h1 : Tendsto (fun h : ℝ => Real.sqrt (1 - h ^ 2)) (nhdsWithin 1 (Iio 1))
      (nhds (Real.sqrt (1 - (1:ℝ) ^ 2))) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa using h1

/-- The 015 chart coordinate is continuous at the chart origin, from the accepted
`common_pack015` Lipschitz-at-origin bound alone. -/
theorem chart_tendsto_origin019 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (k : Sum (Fin 24) (Fin 24)) :
    Tendsto (fun t : ℝ => chart015 q r k t) (nhds 0) (nhds (chart015 q r k 0)) := by
  obtain ⟨η, L, P, hη, hL, hP, hall⟩ := common_pack015 q hq r
  obtain ⟨-, hlip, -, -⟩ := hall k
  have hnear : ∀ᶠ t : ℝ in nhds (0:ℝ), |t| ≤ η := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hη] with t ht
    have : |t - 0| < η := by simpa [Real.dist_eq] using ht
    simpa using this.le
  have hmaj : Tendsto (fun t : ℝ => L * |t|) (nhds 0) (nhds 0) := by
    have : Tendsto (fun t : ℝ => L * |t|) (nhds 0) (nhds (L * |(0:ℝ)|)) :=
      tendsto_const_nhds.mul (continuous_abs.tendsto 0)
    simpa using this
  have hsq : Tendsto (fun t : ℝ => |chart015 q r k t - chart015 q r k 0|)
      (nhds 0) (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall (fun t => abs_nonneg _)) ?_ hmaj
    filter_upwards [hnear] with t ht using hlip t ht
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.dist_eq] using hsq

/-- **Gate B.**  The ACTUAL raw meridian profile (every one of the 48 raw
coordinates) converges at the pole endpoint to its chart-origin value. -/
theorem actual_profile_tendsto_origin019 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (k : Sum (Fin 24) (Fin 24)) :
    Tendsto (fun h : ℝ => profile015 q r k h) (nhdsWithin 1 (Iio 1))
      (nhds (chart015 q r k 0)) := by
  have hcomp : Tendsto (fun h : ℝ => chart015 q r k (Real.sqrt (1 - h ^ 2)))
      (nhdsWithin 1 (Iio 1)) (nhds (chart015 q r k 0)) :=
    (chart_tendsto_origin019 q hq r k).comp sqrt_tendsto_zero019
  refine Tendsto.congr' ?_ hcomp
  filter_upwards [Ioo_mem_nhdsLT_of_mem (Set.mem_Ioc.2 ⟨zero_lt_one, le_rfl⟩)] with h hh
  exact (ray015 q r h hh.1 hh.2 k).symm

/-- **Gate A + B, real half.**  The actual real raw coordinate converges to the
LITERAL pole value `(X070 ... northPole019 j).re`. -/
theorem actual_profile_tendsto_pole_re019 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (j : Fin 24) :
    Tendsto (fun h : ℝ => profile015 q r (Sum.inl j) h) (nhdsWithin 1 (Iio 1))
      (nhds (KWActual070.X070 q.1 q.2 r northPole019 j).re) := by
  rw [← chart_origin_re019 q r j]
  exact actual_profile_tendsto_origin019 q hq r (Sum.inl j)

/-- **Gate A + B, imaginary half.** -/
theorem actual_profile_tendsto_pole_im019 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (j : Fin 24) :
    Tendsto (fun h : ℝ => profile015 q r (Sum.inr j) h) (nhdsWithin 1 (Iio 1))
      (nhds (KWActual070.X070 q.1 q.2 r northPole019 j).im) := by
  rw [← chart_origin_im019 q r j]
  exact actual_profile_tendsto_origin019 q hq r (Sum.inr j)

#print axioms chart_origin_re019
#print axioms chart_origin_im019
#print axioms actual_profile_tendsto_pole_re019
#print axioms actual_profile_tendsto_pole_im019

end KWPassage019
