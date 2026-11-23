/-
Branch zero-profile-bounds-lean-015 — (B) bounded pole VALUES and (W) the weighted
derivative bound for all 48 ACTUAL raw coordinates, with COMMON witnesses.

Mechanism: on `Ioo 0 1` the accepted chart/ray identity `poleChart_ray092` writes the
actual profile as `F = Phi ∘ s` with `s h = sqrt (1 - h^2)`.  Since `s' h = -h / s h`,
the chain rule gives `s h * |deriv F h| = h * |deriv Phi (s h)| <= L`: the square-root
weight cancels the singular ruler factor exactly.  The origin constant `Phi 0` is
RETAINED in the value bound `M = P + L`; no pole value is assumed to vanish.
-/
import ActualProfile015
import ChartBounds092
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWBounds015

open Set
open KWData086
open KWInteger084

/-- The 48 scalar chart coordinates on the ray `(t, 0)`. -/
def chart015 (q : Pair084) (r : ℝ) : Sum (Fin 24) (Fin 24) → ℝ → ℝ :=
  Sum.elim (fun j t => (KWTracePole070.poleChart070 q.1 q.2 r (t, 0) j).re)
           (fun j t => (KWTracePole070.poleChart070 q.1 q.2 r (t, 0) j).im)

/-- The `Fin 3` embedding required by the accepted generic `chart_ray_bound092`. -/
def emb015 (q : Pair084) (r : ℝ) : Sum (Fin 24) (Fin 24) → (ℝ × ℝ → (Fin 3 → ℝ)) :=
  Sum.elim (fun j z => ![(KWTracePole070.poleChart070 q.1 q.2 r z j).re, 0, 0])
           (fun j z => ![(KWTracePole070.poleChart070 q.1 q.2 r z j).im, 0, 0])

theorem emb_comp015 (q : Pair084) (r : ℝ) (k : Sum (Fin 24) (Fin 24)) :
    (fun u : ℝ => emb015 q r k (u, 0) 0) = chart015 q r k := by
  cases k with
  | inl j => funext u; simp only [emb015, chart015, Sum.elim_inl, Matrix.cons_val_zero]
  | inr j => funext u; simp only [emb015, chart015, Sum.elim_inr, Matrix.cons_val_zero]

theorem emb_apply015 (q : Pair084) (r : ℝ) (k : Sum (Fin 24) (Fin 24)) (t : ℝ) :
    emb015 q r k (t, 0) 0 = chart015 q r k t := by
  cases k with
  | inl j => simp only [emb015, chart015, Sum.elim_inl, Matrix.cons_val_zero]
  | inr j => simp only [emb015, chart015, Sum.elim_inr, Matrix.cons_val_zero]

theorem emb_contDiffAt015 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (k : Sum (Fin 24) (Fin 24)) : ContDiffAt ℝ 1 (emb015 q r k) (0, 0) := by
  rw [contDiffAt_pi]
  intro i
  cases k with
  | inl j =>
      fin_cases i
      · simpa only [emb015, Sum.elim_inl, Matrix.cons_val_zero] using
          KWZeroPole092.contDiffAt_chartCoord092 q hq r j
      · simpa only [emb015, Sum.elim_inl, Matrix.cons_val_one, Matrix.head_cons] using
          (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (0:ℝ)) (0,0))
      · simpa only [emb015, Sum.elim_inl] using
          (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (0:ℝ)) (0,0))
  | inr j =>
      fin_cases i
      · simpa only [emb015, Sum.elim_inr, Matrix.cons_val_zero] using
          KWZeroPole092.contDiffAt_chartCoordIm092 q hq r j
      · simpa only [emb015, Sum.elim_inr, Matrix.cons_val_one, Matrix.head_cons] using
          (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (0:ℝ)) (0,0))
      · simpa only [emb015, Sum.elim_inr] using
          (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (0:ℝ)) (0,0))

/-- The accepted chart/ray identity, at every raw coordinate. -/
theorem ray015 (q : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (k : Sum (Fin 24) (Fin 24)) :
    profile015 q r k h = chart015 q r k (Real.sqrt (1 - h ^ 2)) := by
  cases k with
  | inl j =>
      show (KWActual070.traceProfile070 q.1 q.2 r h j).re
          = (KWTracePole070.poleChart070 q.1 q.2 r (Real.sqrt (1 - h ^ 2), 0) j).re
      rw [← KWZeroPole092.poleChart_ray092 q r h hh0 hh1]
  | inr j =>
      show (KWActual070.traceProfile070 q.1 q.2 r h j).im
          = (KWTracePole070.poleChart070 q.1 q.2 r (Real.sqrt (1 - h ^ 2), 0) j).im
      rw [← KWZeroPole092.poleChart_ray092 q r h hh0 hh1]

/-- Per-coordinate chart package from the accepted generic bound. -/
theorem chart_pack015 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (k : Sum (Fin 24) (Fin 24)) :
    ∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧
      (∀ t : ℝ, |t| ≤ η → DifferentiableAt ℝ (chart015 q r k) t) ∧
      (∀ t : ℝ, |t| ≤ η → |chart015 q r k t - chart015 q r k 0| ≤ L * |t|) ∧
      (∀ t : ℝ, |t| ≤ η → |deriv (chart015 q r k) t| ≤ L) := by
  obtain ⟨η, L, hη, hL, hd, hi, hc⟩ :=
    KWLaneB092.chart_ray_bound092 (emb_contDiffAt015 q hq r k)
  refine ⟨η, L, hη, hL, ?_, ?_, ?_⟩
  · intro t ht
    have h0 : DifferentiableAt ℝ (fun u : ℝ => emb015 q r k (u, 0)) t := hd t ht
    have := (differentiableAt_pi.mp h0) 0
    rwa [emb_comp015 q r k] at this
  · intro t ht
    have hpi := norm_le_pi_norm (emb015 q r k (t, 0) - emb015 q r k (0, 0)) 0
    have hb := hi t ht
    rw [Pi.sub_apply, Real.norm_eq_abs, emb_apply015, emb_apply015] at hpi
    exact le_trans hpi hb
  · intro t ht
    have := hc t ht 0
    rwa [emb_comp015 q r k] at this

/-- COMMON `η, L, P` for all 48 coordinates (finite `inf'`/`sup'` over `Fin 24 ⊕ Fin 24`). -/
theorem common_pack015 (q : Pair084) (hq : PairCore084 q) (r : ℝ) :
    ∃ η L P : ℝ, 0 < η ∧ 0 ≤ L ∧ 0 ≤ P ∧
      ∀ k : Sum (Fin 24) (Fin 24),
        (∀ t : ℝ, |t| ≤ η → DifferentiableAt ℝ (chart015 q r k) t) ∧
        (∀ t : ℝ, |t| ≤ η → |chart015 q r k t - chart015 q r k 0| ≤ L * |t|) ∧
        (∀ t : ℝ, |t| ≤ η → |deriv (chart015 q r k) t| ≤ L) ∧
        |chart015 q r k 0| ≤ P := by
  classical
  choose η L hη hL hd hi hc using chart_pack015 q hq r
  have hne : (Finset.univ : Finset (Sum (Fin 24) (Fin 24))).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne η, Finset.univ.sup' hne L,
    Finset.univ.sup' hne (fun k => |chart015 q r k 0|), ?_, ?_, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hne).2 (fun k _ => hη k)
  · obtain ⟨k0, hk0⟩ := hne
    exact le_trans (hL k0) (Finset.le_sup' L hk0)
  · obtain ⟨k0, hk0⟩ := hne
    exact le_trans (abs_nonneg (chart015 q r k0 0))
      (Finset.le_sup' (fun k => |chart015 q r k 0|) hk0)
  · intro k
    have hlow : Finset.univ.inf' hne η ≤ η k := Finset.inf'_le η (Finset.mem_univ k)
    have hhigh : L k ≤ Finset.univ.sup' hne L := Finset.le_sup' L (Finset.mem_univ k)
    refine ⟨fun t ht => hd k t (le_trans ht hlow), fun t ht => ?_,
      fun t ht => le_trans (hc k t (le_trans ht hlow)) hhigh,
      Finset.le_sup' (fun k => |chart015 q r k 0|) (Finset.mem_univ k)⟩
    exact le_trans (hi k t (le_trans ht hlow))
      (by nlinarith [abs_nonneg t, hhigh])

/-- (B) and (W) on the ACTUAL coordinates, with witnesses common to all 48. -/
theorem actual_pole_bounds015 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) :
    ∃ δ hpole C M : ℝ,
      0 < δ ∧ δ < hpole ∧ hpole < 1 ∧ 0 ≤ C ∧ 0 ≤ M ∧
      (∀ k : Sum (Fin 24) (Fin 24), ∀ t ∈ Ioo (0:ℝ) δ,
          profile015 q r k t = 0 ∧ deriv (profile015 q r k) t = 0) ∧
      (∀ k : Sum (Fin 24) (Fin 24), ∀ h ∈ Ico hpole (1:ℝ), |profile015 q r k h| ≤ M) ∧
      (∀ k : Sum (Fin 24) (Fin 24), ∀ h ∈ Ico hpole (1:ℝ),
          Real.sqrt (1 - h ^ 2) * |deriv (profile015 q r k) h| ≤ C) := by
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := actual_collar015 q hq r hr
  obtain ⟨η, L, P, hη, hL, hP, hpack⟩ := common_pack015 q hq r
  set hpole : ℝ := max (Real.sqrt (max 0 (1 - η ^ 2))) ((1 + δ) / 2) with hpdef
  have hp1 : hpole < 1 := by
    refine max_lt ?_ (by linarith)
    have hlt : max 0 (1 - η ^ 2) < 1 := by
      refine max_lt one_pos ?_
      nlinarith
    calc Real.sqrt (max 0 (1 - η ^ 2)) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (le_max_left _ _) hlt
      _ = 1 := Real.sqrt_one
  have hδp : δ < hpole := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hp0 : (0:ℝ) < hpole := lt_trans hδ0 hδp
  refine ⟨δ, hpole, L, P + L, hδ0, hδp, hp1, hL, by linarith, hcol, ?_, ?_⟩
  all_goals {
    intro k h hh
    obtain ⟨hdk, hik, hck, hPk⟩ := hpack k
    have hh0 : (0:ℝ) < h := lt_of_lt_of_le hp0 hh.1
    have hh1 : h < 1 := hh.2
    have hmem : h ∈ Ioo (0:ℝ) 1 := ⟨hh0, hh1⟩
    have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - h ^ 2) with hsdef
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    have hs2 : s ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
    have hs1 : s ≤ 1 := by nlinarith [hs0, hs2, sq_nonneg h]
    -- the ray radius is inside the chart radius
    have hsq : Real.sqrt (max 0 (1 - η ^ 2)) ≤ h := le_trans (le_max_left _ _) hh.1
    have hmax : max 0 (1 - η ^ 2) ≤ h ^ 2 := by
      have h1 : Real.sqrt (max 0 (1 - η ^ 2)) ^ 2 = max 0 (1 - η ^ 2) :=
        Real.sq_sqrt (le_max_left _ _)
      nlinarith [Real.sqrt_nonneg (max 0 (1 - η ^ 2))]
    have hsη : s ≤ η := by
      have : 1 - h ^ 2 ≤ η ^ 2 := by nlinarith [le_max_right (0:ℝ) (1 - η ^ 2)]
      nlinarith [hs0, hs2, hη]
    have hts : |s| ≤ η := by rwa [abs_of_pos hs0]
    have hray : profile015 q r k h = chart015 q r k s := ray015 q r h hh0 hh1 k
    -- the derivative of the ray radius
    have hq2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * h)) h := by
      simpa using (hasDerivAt_pow 2 h).const_sub (1:ℝ)
    have hsder : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-(2 * h) / (2 * s)) h :=
      hq2.sqrt (ne_of_gt hpos)
    have hchart : HasDerivAt (chart015 q r k) (deriv (chart015 q r k) s) s :=
      (hdk s hts).hasDerivAt
    have hcomp : HasDerivAt (fun x : ℝ => chart015 q r k (Real.sqrt (1 - x ^ 2)))
        (deriv (chart015 q r k) s * (-(2 * h) / (2 * s))) h := hchart.comp h hsder
    have hev : profile015 q r k =ᶠ[nhds h]
        (fun x : ℝ => chart015 q r k (Real.sqrt (1 - x ^ 2))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx using ray015 q r x hx.1 hx.2 k
    have hF : HasDerivAt (profile015 q r k)
        (deriv (chart015 q r k) s * (-(2 * h) / (2 * s))) h :=
      hcomp.congr_of_eventuallyEq hev
    first
    | -- (B)
      (rw [hray]
       have hb := hik s hts
       have : |chart015 q r k s| ≤ |chart015 q r k 0| + |chart015 q r k s - chart015 q r k 0| := by
         have := abs_add (chart015 q r k 0) (chart015 q r k s - chart015 q r k 0)
         simpa using this
       have habs : |s| ≤ 1 := by rwa [abs_of_pos hs0]
       nlinarith [hb, hPk, this, hL, abs_nonneg (chart015 q r k s - chart015 q r k 0)])
    | -- (W)
      (rw [hF.deriv, abs_mul]
       have habs : |(-(2 * h)) / (2 * s)| = h / s := by
         rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * h),
           abs_of_pos (by positivity : (0:ℝ) < 2 * s)]
         field_simp
         ring
       rw [habs]
       have hcancel : s * (|deriv (chart015 q r k) s| * (h / s))
           = h * |deriv (chart015 q r k) s| := by field_simp; ring
       rw [hcancel]
       nlinarith [hck s hts, abs_nonneg (deriv (chart015 q r k) s), hh1.le, hh0.le]) }

end KWBounds015
