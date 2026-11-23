/-
Packet 093 frozen DATA module.

ONLY literal aliases and the named packaging predicate required by the frozen
093 plan ("Frozen target, authority and decision", clauses 1-5).  Nothing is
proved here and nothing new is defined about the physics: every object below is
either an accepted constant of the 070 / 084 / 085-086 / 092 chain or a literal
abbreviation of one.

* `s093 h`            is the literal chart distance `sqrt (1 - h^2)`;
* `chartRe093/chartIm093` are the 24-coordinate REAL and IMAGINARY parts of the
  ACCEPTED Cartesian cap chart `KWTracePole070.poleChart070` of the actual pair;
* `ClassT093 n p r`   packages plan clauses 2-5 on the ACTUAL meridian
  coefficient vectors `KWData086.uMer086 / vMer086` and their ACTUAL height
  derivatives `du086 / dv086`.  Every clause is written out; no clause is hidden
  behind a further abbreviation and no clause is an assumed hypothesis.

The bounds are COORDINATE bounds (`|x i| <= C * s`), not a norm statement; the
later energy uses the literal Gram, never the finite-Pi supremum norm.

Clause 1 of the plan (the pole value is zero) is NOT part of `ClassT093`: it is
a separate conjunct of the final theorem, so that the packaging predicate cannot
silently absorb it.
-/
import ZeroPole092
import ChartBounds092

set_option autoImplicit false

noncomputable section

namespace KWHigh093

open Set Filter Topology
open KWInteger084
open KWData086
open KWActual070
open KWTracePole070
open KWPole066
open KWZeroPole092
open scoped ContDiff

/-! ### 1. The literal chart distance coordinate. -/

/-- The literal distance coordinate `s(h) = sqrt (1 - h^2)` of the cap chart. -/
noncomputable def s093 (h : ℝ) : ℝ := Real.sqrt (1 - h ^ 2)

theorem s093_eq093 (h : ℝ) : s093 h = Real.sqrt (1 - h ^ 2) := rfl

/-! ### 2. The two 24-coordinate real charts of the accepted cap chart. -/

/-- The 24 REAL coordinates of the accepted Cartesian cap chart. -/
noncomputable def chartRe093 (p : Pair084) (r : ℝ) : ℝ × ℝ → (Fin 24 → ℝ) :=
  fun q => re066 (poleChart070 p.1 p.2 r q)

/-- The 24 IMAGINARY coordinates of the accepted Cartesian cap chart. -/
noncomputable def chartIm093 (p : Pair084) (r : ℝ) : ℝ × ℝ → (Fin 24 → ℝ) :=
  fun q => im066 (poleChart070 p.1 p.2 r q)

theorem chartRe093_apply093 (p : Pair084) (r : ℝ) (q : ℝ × ℝ) (i : Fin 24) :
    chartRe093 p r q i = (poleChart070 p.1 p.2 r q i).re := rfl

theorem chartIm093_apply093 (p : Pair084) (r : ℝ) (q : ℝ × ℝ) (i : Fin 24) :
    chartIm093 p r q i = (poleChart070 p.1 p.2 r q i).im := rfl

/-! ### 3. The named packaging predicate: plan clauses 2, 3, 4 and 5. -/

/-- **`ClassT093 n p r`** — the analytic class of the frozen 093 plan, clauses
2-5, stated on the ACTUAL meridian profiles.  All six conjuncts are visible.

1. (plan clause 2) every one of the 24 coordinates of BOTH actual meridians is
   smooth — infinite order, not merely `C¹` — on the open interior `Ioo 0 1`;
2. (plan clause 3) ONE pair/radius-dependent `0 < delta < 1` whose open
   equatorial collar `Ioo 0 delta` kills all 48 real coordinates;
3. (plan clause 4) ONE pair/radius/mode-dependent `C` and threshold `rho < 1`
   giving the `O(s)` value bound and the `s`-WEIGHTED actual-derivative bound
   for EVERY `h` in `Ioo rho 1` and EVERY coordinate;
4. (plan clause 5) coordinatewise left limits at the pole;
5. (plan clause 5) the ACTUAL smooth cap witness and its ray agreement;
6. (plan clause 5) the ORIGINAL mode reconstruction, at the ORIGINAL frame angle
   `theta` inside `Uc066`, with the integer index only in the scalar phase. -/
def ClassT093 (n : ℤ) (p : Pair084) (r : ℝ) : Prop :=
  (∀ i : Fin 24,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => uMer086 p r h i) (Set.Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => vMer086 p r h i) (Set.Ioo (0 : ℝ) 1))
  ∧ (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ i : Fin 24,
      uMer086 p r h i = 0 ∧ vMer086 p r h i = 0)
  ∧ (∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ h ∈ Set.Ioo ρ 1, ∀ i : Fin 24,
      |uMer086 p r h i| ≤ C * s093 h ∧ |vMer086 p r h i| ≤ C * s093 h ∧
      s093 h * |du086 p r h i| ≤ C ∧ s093 h * |dv086 p r h i| ≤ C)
  ∧ (∀ i : Fin 24,
      Filter.Tendsto (fun h : ℝ => uMer086 p r h i)
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) ∧
      Filter.Tendsto (fun h : ℝ => vMer086 p r h i)
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0))
  ∧ (ContDiffAt ℝ (∞ : WithTop ℕ∞) (poleChart070 p.1 p.2 r) (0, 0) ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        poleChart070 p.1 p.2 r (s093 h, 0) = traceProfile070 p.1 p.2 r h)
  ∧ (∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      X070 p.1 p.2 r (rot070 θ (meridian070 h))
        = Xi084 n θ (X070 p.1 p.2 r (meridian070 h)))

end KWHigh093
