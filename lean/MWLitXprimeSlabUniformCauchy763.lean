import MWLitXprimeLocalC1Identification760
import BoxSlab265
set_option autoImplicit false
open Set Filter
open scoped Topology
open KWTargetPerturbation
namespace MWLitXprimeSlabUniformCauchy763

/-! Job mwlit-x3a1-763-abb851 (MW-LIT-L3B-Y4-XPRIME-X3A1-SLAB-UNIFORM-CAUCHY-763-Lean), contract 752 unit X3a,
first half (review 752 F7 split). At k = mu = 0, gamma = 1/3, period 6, rho(y) = y, Q = Q0box 0, Slab = {0 < y < 4}:
the `XPred` witnesses of an `Nx`-Cauchy sequence, and their four `RhoD` fields, are uniformly Cauchy on all of
`Slab`. No limit field, no C1 limit, no trace or bound of a limit (those are X3a-ii). -/

/-- A tangential translation that preserves a field on the open slab preserves each `RhoD` field there:
the translated field agrees with the field near `p` (open `Slab`), and the height `p 3` is unchanged. -/
theorem RhoD_translate {f : Point → KWFmu370.St} {v : Point} (hv : v 3 = 0)
    (hf : ∀ x ∈ KWMW272.Slab, f (x + v) = f x) (i : Fin 4) {p : Point} (hp : p ∈ KWMW272.Slab) :
    KWXprimeU1.RhoD f i (p + v) = KWXprimeU1.RhoD f i p := by
  have hev : (fun x => f (x + v)) =ᶠ[𝓝 p] f :=
    Filter.eventuallyEq_of_mem (KWMW272.Slab_open.mem_nhds hp) hf
  have h3 : (p + v) 3 = p 3 := by rw [Pi.add_apply, hv, add_zero]
  unfold KWXprimeU1.RhoD
  rw [h3, ← fderiv_comp_add_right, hev.fderiv_eq]

/-- T6 (derivative periodicity): `PeriodicInterior 0` passes from a field to each of its `RhoD` fields. -/
theorem periodicInterior_RhoD {f : Point → KWFmu370.St}
    (hper : KWGraph545.PeriodicInterior 0 f) (i : Fin 4) :
    KWGraph545.PeriodicInterior 0 (KWXprimeU1.RhoD f i) := by
  intro p hp j
  have hne : (3 : Fin 4) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
  exact RhoD_translate (Pi.single_eq_of_ne hne _) (fun x hx => hper x hx j) i hp

/-- T7: a `RhoD` field of a C1 field on the open slab is continuous there. -/
theorem RhoD_continuousOn {f : Point → KWFmu370.St} (hf : ContDiffOn ℝ 1 f KWMW272.Slab) (i : Fin 4) :
    ContinuousOn (KWXprimeU1.RhoD f i) KWMW272.Slab := by
  have hd : ContinuousOn (fun p => fderiv ℝ f p (Pi.single i 1)) KWMW272.Slab :=
    (hf.continuousOn_fderiv_of_isOpen KWMW272.Slab_open le_rfl).clm_apply continuousOn_const
  exact (continuous_apply 3).continuousOn.smul hd

/-- Promotion of a box Cauchy bound to `Slab` through accepted `KWFprimeBoxSlab265.boxToSlab_holds`. -/
theorem slab_cauchy_of_box {F : ℕ → Point → KWFmu370.St}
    (hc : ∀ n, ContinuousOn (F n) KWMW272.Slab) (hper : ∀ n, KWGraph545.PeriodicInterior 0 (F n))
    {N : ℕ} {ε : ℝ} (hbox : ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ KWMW268.Q0box 0, ‖F m p - F n p‖ ≤ ε) :
    ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab, ‖F m p - F n p‖ ≤ ε := by
  intro m hm n hn
  refine KWFprimeBoxSlab265.boxToSlab_holds (F m - F n) ε ((hc m).sub (hc n)) ?_ (hbox m hm n hn)
  intro p hp j
  simp only [Pi.sub_apply]
  rw [hper m p hp j, hper n p hp j]

theorem x3a1_slab_uniform_cauchy {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ∃ u : ℕ → Point → KWFmu370.St,
      (∀ n, ContDiffOn ℝ 1 (u n) KWMW272.Slab) ∧
      (∀ n, KWGraph545.PeriodicInterior 0 (u n)) ∧
      (∀ n, Set.EqOn (u n) (KWHmu396.Tq 0 0 (q n).val) (KWMW268.Q0box 0)) ∧
      (∀ n, KWXprimeU1.TraceBC (u n)) ∧
      (∀ n, ∀ i : Fin 4, KWGraph545.PeriodicInterior 0 (KWXprimeU1.RhoD (u n) i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab,
        ‖u m p - u n p‖ ≤ ε) ∧
      (∀ i : Fin 4, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab,
        ‖KWXprimeU1.RhoD (u m) i p - KWXprimeU1.RhoD (u n) i p‖ ≤ ε) := by
  have hw : ∀ n, ∃ u : Point → KWFmu370.St, ContDiffOn ℝ 1 u KWMW272.Slab ∧
      KWGraph545.PeriodicInterior 0 u ∧ Set.EqOn u (KWHmu396.Tq 0 0 (q n).val) (KWMW268.Q0box 0) ∧
      KWXprimeU1.TraceBC u := fun n => by
    obtain ⟨u, hu, hup, hue, -, hut⟩ := (q n).property
    exact ⟨u, hu, hup, hue, hut⟩
  choose u hu hup hue hut using hw
  have hDp : ∀ n, ∀ i : Fin 4, KWGraph545.PeriodicInterior 0 (KWXprimeU1.RhoD (u n) i) :=
    fun n i => periodicInterior_RhoD (hup n) i
  refine ⟨u, hu, hup, hue, hut, hDp, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := MWLitXprimeUniformSlotLimit755.cauchy_Nx hq ε hε
    refine ⟨N, slab_cauchy_of_box (fun n => (hu n).continuousOn) hup ?_⟩
    intro m hm n hn p hp
    rw [hue m hp, hue n hp]
    exact (MWLitXprimeUniformSlotLimit755.Tq_diff_le q m n hp).trans (hN m hm n hn).le
  · intro i ε hε
    obtain ⟨N, hN⟩ := MWLitXprimeUniformSlotLimit755.cauchy_Nx hq ε hε
    refine ⟨N, slab_cauchy_of_box (fun n => RhoD_continuousOn (hu n) i) (fun n => hDp n i) ?_⟩
    intro m hm n hn p hp
    rw [KWXprimeCore292.RhoD_congr (hue m) i hp, KWXprimeCore292.RhoD_congr (hue n) i hp]
    exact (MWLitXprimeUniformSlotLimit755.RhoD_diff_le q i m n hp).trans (hN m hm n hn).le

end MWLitXprimeSlabUniformCauchy763
