import MWLitSpModeContract784
set_option autoImplicit false
noncomputable section
namespace MWLitInputChartDetermination891

/-! Job mwlit-hqchart-891-33f96b (MW-LIT-D23-SPMODE-I2-HMU-CHART-DETERMINATION-891-Lean).
Chart determination on the original `KWHmu396.HmuQ 0 0 = HmuSub 0 0 ⧸ Kh 0 0`: a class whose descended
chart `Tq` vanishes on `Q0box 0` is zero. Proof uses only the literal definitions `Kh`/`HmuQ`/`Tq`
(Hmu396:62-75), `T268 = TV` (Carriers268:52-63) and Mathlib quotient API; no Hmu396 theorem is used. -/

theorem hmuQ_eq_zero_of_chart (q : KWHmu396.HmuQ 0 0)
    (hq : Set.EqOn (KWHmu396.Tq 0 0 q) 0 (KWMW268.Q0box 0)) :
    q = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (KWHmu396.Kh 0 0) q
  -- the representing T268 field vanishes on `Q0box 0` by `hq`, outside it by the zero extension of `TV`
  have hT : KWMW268.T268 0 ((KWHmu396.HmuSub 0 0).subtype v) = 0 := by
    funext p
    by_cases hp : p ∈ KWMW268.Q0box 0
    · exact hq hp
    · exact KWMW268.TV_off 0 (v : KWMW268.MState 0) hp
  have hv : v ∈ KWHmu396.Kh 0 0 := by
    rw [KWHmu396.Kh, Submodule.mem_comap, LinearMap.mem_ker]
    exact hT
  exact (Submodule.Quotient.mk_eq_zero (KWHmu396.Kh 0 0)).2 hv

theorem xprime_eq_of_chart (u v : KWXprimeU1.Xprime)
    (h : Set.EqOn (KWHmu396.Tq 0 0 u.val)
      (KWHmu396.Tq 0 0 v.val) (KWMW268.Q0box 0)) :
    u = v := by
  have h0 : u.val - v.val = 0 := by
    apply hmuQ_eq_zero_of_chart
    intro p hp
    simp only [map_sub, Pi.sub_apply, h hp, sub_self, Pi.zero_apply]
  exact Subtype.ext (sub_eq_zero.1 h0)

end MWLitInputChartDetermination891
