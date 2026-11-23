import XprimeU1
import Membership368

noncomputable section
set_option autoImplicit false
namespace KWXNorm371
open Set Filter
open scoped Topology
open KWTargetPerturbation

abbrev St := KWFmu370.St
abbrev Q := KWMW268.Q0box 0
abbrev Xprime := KWXprimeU1.Xprime
abbrev RhoD := KWXprimeU1.RhoD

noncomputable def pCenter : Point := fun i => if i = 3 then 2 else 0

theorem pCenter_mem : pCenter ∈ Q := by
  constructor
  · intro i
    have hi : (Fin.castSucc i : Fin 4) ≠ 3 := by
      intro h
      have hv := congrArg Fin.val h
      change (i : ℕ) = 3 at hv
      omega
    simp [pCenter, hi, KWMW268.a]
  · norm_num [pCenter]

/-- Transport uses the open cell, with no differentiability asserted at its faces. -/
theorem RhoD_congr {u v : Point → St} (he : EqOn u v Q) (i : Fin 4) :
    EqOn (RhoD u i) (RhoD v i) Q := by
  intro p hp
  have hn : u =ᶠ[𝓝 p] v :=
    Filter.eventuallyEq_of_mem ((KWL0321.Q0box_open 0).mem_nhds hp) he
  simp only [KWXprimeU1.RhoD, hn.fderiv_eq]

theorem chart_bounds (x : Xprime) :
    ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C (KWHmu396.Tq 0 0 x.val) ∧
      ∀ i : Fin 4, KWFprime255.RhoBound C (RhoD (KWHmu396.Tq 0 0 x.val) i) := by
  obtain ⟨u, -, -, he, hb, -⟩ := x.property
  obtain ⟨C, hC, hu, hi⟩ := hb
  exact ⟨C, hC, KWXprimeU1.RhoBound_congr he hu,
    fun i => KWXprimeU1.RhoBound_congr (RhoD_congr he i) (hi i)⟩

theorem quotient_zero_of_chart (q : KWHmu396.HmuQ 0 0)
    (h : ∀ p ∈ Q, KWHmu396.Tq 0 0 q p = 0) : q = 0 := by
  obtain ⟨v, rfl⟩ := KWHmu396.mkH_surj q
  rw [KWHmu396.mkH_eq_zero]
  funext p
  by_cases hp : p ∈ Q
  · exact h p hp
  · exact KWMW268.TV_off 0 v.val hp

end KWXNorm371
