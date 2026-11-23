/-
Branch zero-profile-bounds-lean-015 — the 48 ACTUAL raw coordinate profiles,
their full interior regularity and the ONE common equatorial zero collar.

`profile015 q r` is the literal `Sum.elim` of the accepted `uMer086`/`vMer086`
coordinate functions.  No selector (`selA092`/`selB092`) is used: all 24 raw real
and all 24 raw imaginary coordinates are retained.
-/
import InteriorCollar092
import ZeroPole092

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWBounds015

open Set
open KWData086
open KWInteger084

/-- The 48 actual coordinate profiles, indexed by `Fin 24 ⊕ Fin 24`
(`inl j` = real coordinate `j`, `inr j` = imaginary coordinate `j`). -/
def profile015 (q : Pair084) (r : ℝ) : Sum (Fin 24) (Fin 24) → ℝ → ℝ :=
  Sum.elim (fun j h => uMer086 q r h j) (fun j h => vMer086 q r h j)

/-- (S) Full interior regularity, at the ACCEPTED top smoothness (not lowered to C1). -/
theorem actual_smooth015 (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (k : Sum (Fin 24) (Fin 24)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (profile015 q r k) (Ioo (0:ℝ) 1) := by
  obtain ⟨hR, hI⟩ := hq
  cases k with
  | inl j =>
      exact KWGlobal067.contDiffOn_re067
        (KWTraceInterior070.traceProfile070_contDiffOn q.1 q.2 hR hI r) j
  | inr j =>
      exact KWGlobal067.contDiffOn_im067
        (KWTraceInterior070.traceProfile070_contDiffOn q.1 q.2 hR hI r) j

/-- Generic: a function vanishing on an open interval has vanishing derivative there. -/
theorem deriv_zero_on_open015 {F : ℝ → ℝ} {δ : ℝ}
    (h0 : ∀ t ∈ Ioo (0:ℝ) δ, F t = 0) : ∀ t ∈ Ioo (0:ℝ) δ, deriv F t = 0 := by
  intro t ht
  have hev : F =ᶠ[nhds t] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using h0 x hx
  rw [hev.deriv_eq]
  simp

/-- (Z) ONE common equatorial zero collar for all 48 coordinates, from the accepted
070 vector collar.  Uses `0 < r`; does not use the mode law. -/
theorem actual_collar015 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ k : Sum (Fin 24) (Fin 24), ∀ t ∈ Ioo (0:ℝ) δ,
        profile015 q r k t = 0 ∧ deriv (profile015 q r k) t = 0 := by
  obtain ⟨hR, hI⟩ := hq
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := KWTraceCollar070.traceProfile070_collar q.1 q.2 hR hI r hr
  refine ⟨δ, hδ0, hδ1, ?_⟩
  have hval : ∀ k : Sum (Fin 24) (Fin 24), ∀ t ∈ Ioo (0:ℝ) δ, profile015 q r k t = 0 := by
    intro k t ht
    have hzero : ∀ j : Fin 24, KWActual070.traceProfile070 q.1 q.2 r t j = 0 :=
      fun j => congrFun (hδ t ht) j
    cases k with
    | inl j =>
        show (KWActual070.traceProfile070 q.1 q.2 r t j).re = 0
        rw [hzero j]; simp
    | inr j =>
        show (KWActual070.traceProfile070 q.1 q.2 r t j).im = 0
        rw [hzero j]; simp
  intro k t ht
  exact ⟨hval k t ht, deriv_zero_on_open015 (hval k) t ht⟩

end KWBounds015
