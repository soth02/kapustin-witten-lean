import Input3FiniteImageAssembly

open Set KWTargetPerturbation KWXprimeU1 Input3ImageData Input3SourceCutoffs
set_option autoImplicit false
noncomputable section
namespace Input3FiniteDimg

/-- The original 914 projector chart law. -/
abbrev ProjectionChart (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime) : Prop :=
  ∀ n u, EqOn (chart (PiX n u))
    (MWLitSpModeContract784.modeProjFun n (chart u)) (KWMW268.Q0box 0)

/-- Physical image recovery at each individual nonzero projected datum. -/
def NonzeroImage (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime) : Prop :=
  ∀ n, n≠0 → ∀ (v : Xprime) (F : Point → KWFmu370.St), ContinuousOn F KWMW272.Slab →
    KWGraph545.PeriodicInterior 0 F → ImageEq F (PiX n v) → ∀ p ∈ KWMW268.Q0box 0,
      RowImage (PiX n v) F p

/-- The physical action is insensitive to the values of a representative
off the original open cell. This version only needs a chart representative
for the sum; the individual canonical representatives have full regularity. -/
theorem dimg_chart (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime)
    (hI2 : ProjectionChart PiX) (hnonzero : NonzeroImage PiX)
    (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → Xprime) (F : Point → KWFmu370.St)
    (hFe : ImageEq F (∑ n ∈ S, PiX n (w n))) (p : Point) (hp : p ∈ KWMW268.Q0box 0) :
    RowImage (∑ n ∈ S, PiX n (w n)) F p := by
  apply finite_sum S (fun n => PiX n (w n)) F hFe hp
  intro n _
  let G := representative (PiX n (w n))
  obtain ⟨hc,hper,he⟩ := representative_spec (PiX n (w n))
  by_cases hz : n=0
  · subst n
    exact dimg_zero PiX hI2 (w 0) _ hc hper he p hp
  · exact hnonzero n hz (w n) G hc hper he p hp

/-- The corrected 920 Dimg application with its original finite set, original
physical operator, representative, evaluation point, and all four Nx slots. -/
theorem dimg_of_nonzero (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime)
    (hI2 : ProjectionChart PiX) (hnonzero : NonzeroImage PiX)
    (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → Xprime) (F : Point → KWFmu370.St)
    (_hFc : ContinuousOn F KWMW272.Slab) (_hFp : KWGraph545.PeriodicInterior 0 F)
    (hFe : ImageEq F (∑ n ∈ S, PiX n (w n))) (p : Point) (hp : p ∈ KWMW268.Q0box 0) :
    action 0 (weighted F) p = KWHmu396.Tq 0 0 (∑ n ∈ S, PiX n (w n)).val p ∧
    ∀ j : Fin 4, action j.succ (weighted F) p =
      RhoD (KWHmu396.Tq 0 0 (∑ n ∈ S, PiX n (w n)).val) j p :=
  dimg_chart PiX hI2 hnonzero S w F hFe p hp

end Input3FiniteDimg
