/-
Job zero-passage-f2-join-031 (Z0-PASS-F2-Lean), gate module.
Actual profile-density decomposition and full-interval integrability on the ORIGINAL
domain q : Pair084, PairCore084 q, 0 < r, Mode084 0 q r, from accepted suppliers only:
  zero_current_derivative014 (KWZeroCompact014), der_int_children029 (KWDerInt029),
  raw_int030 (KWRawInt030), compact_integral_limit105 (KWLimitA105).
No hypothetical integrability premise survives.
-/
import Consumer030
import DerInt029
import ZeroCompact014
import CompactIntegralLimit105
import PhysicalData096

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace KWPassageF2031
open Set Filter Topology MeasureTheory
open KWInteger084 KWData086 KWCurrent009 KWCompact010 KWPhysK2096 KWProfileData090
open KWZeroCompact014 KWDerInt029 KWRawInt030 KWLimitA105

/-- f = D + Ru + Rv + J' pointwise on the open interval (from the accepted 014 derivative). -/
theorem f_decomp031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    ∀ h : ℝ, 0 < h → h < 1 →
      profileDensity090 0 q r h
        = D010 q r h + Ru010 q r h + Rv010 q r h
          + deriv (fun t : ℝ => current009 0 q r t) h := by
  intro h h0 h1
  rw [(zero_current_derivative014 q r h hq hr hm h0 h1).deriv]
  ring

/-- Actual f is Lebesgue integrable on Ioo 0 1 (D, deriv J from 029; Ru, Rv from 030). -/
theorem f_integrable031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    IntegrableOn (fun h : ℝ => profileDensity090 0 q r h) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨hD, hJ⟩ := der_int_children029 q hq r hr hm
  obtain ⟨_, _, hu, hv⟩ := raw_int030 q hq r hr hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRu⟩ := hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRv⟩ := hv
  have hsum : IntegrableOn
      (fun h : ℝ => D010 q r h + Ru010 q r h + Rv010 q r h
        + deriv (fun t : ℝ => current009 0 q r t) h) (Ioo (0:ℝ) 1) volume :=
    ((hD.add hRu).add hRv).add hJ
  exact hsum.congr_fun
    (fun h hh => (f_decomp031 q hq r hr hm h hh.1 hh.2).symm) measurableSet_Ioo

/-- compact_integral_limit105 applied to the ACTUAL f along any interior a_k -> 0, b_k -> 1. -/
theorem f_compact_limit031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) {a b : ℕ → ℝ}
    (hlo : ∀ k, 0 < a k) (hab : ∀ k, a k < b k) (hhi : ∀ k, b k < 1)
    (ha : Tendsto a atTop (nhds (0:ℝ))) (hb : Tendsto b atTop (nhds (1:ℝ))) :
    Tendsto (fun k => ∫ h in (a k)..(b k), profileDensity090 0 q r h) atTop
      (nhds (∫ h in Ioo (0:ℝ) 1, profileDensity090 0 q r h)) :=
  compact_integral_limit105 (f_integrable031 q hq r hr hm) hlo hab hhi ha hb

end KWPassageF2031
