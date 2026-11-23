import Join291R277
import HxJ2282R277
import J2Curry282R277
import CurryIso312R277

/-!
# STATIC-SZA-JPRIME-Lean (job static-sza-jprime-lean-311; owned rebuild in job static-sza-jprime-sep-join-r2-repair-lean-345: import CurryIso312, namespace KWJPrime345)

(a) `Jp := KWSzaHxJ2282.J2 muX J0` (270 R5's `J' = (fibre N^2) o J`), where `J0` is the
280 SEAMM map at `muX` with `CurryIso` discharged by 292 (`Classical.choose seamm_muX`).
Nothing is restated: `J2`, `seamm_muX`, `fhatL`, `sza_of_join_anyJ` are imported.
(b) `KWJoin291.sza_of_join_anyJ` at `Jp`; `PlanVV ℂ` and `SeparableSpace (Carrier muX)` stay
named binders (077 RULES-ADDED overlay ruling); `hx`, `hN` stay named (written 197).
(c) the hs-indexed hannihilator adapter at `Jp`, in the literal binder shape of
`minimum_kw_target_of_deep` (Bridges171.lean:234-235).
-/

set_option autoImplicit false

noncomputable section

namespace KWJPrime345

open MeasureTheory KWSzaHtail258

/-- The 280 SEAMM map at `muX`, `CurryIso` discharged (292 `seamm_muX`). -/
def J0 : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
    Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ) :=
  Classical.choose KWCurryIso292.seamm_muX

/-- `J0` is 291's `J291` at the discharged `CurryIso` (definitional). -/
theorem J0_eq_J291 : J0 = KWJoin291.J291 KWCurryIso292.curryIso_muX := rfl

/-- The 262 (b) fibre law of `J0`, unconditionally. -/
theorem J0_fibre (f : KWA3OutputL2.OutputL2) : ∀ᵐ t ∂(volume : Measure ℝ),
    (((J0 f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
        Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) :
        KWSeamm280.X3 → KWA3OutputL2.OutputValue) =ᵐ[KWSeamm280.muX]
      fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x)) :=
  Classical.choose_spec KWCurryIso292.seamm_muX f

/-- (a) `J' := (fibre N^2) o J0` (282 `J2`), in the literal 258 binder type. -/
def Jp : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
    Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ) :=
  KWSzaHxJ2282.J2 KWSeamm280.muX J0

theorem Jp_apply (f : KWA3OutputL2.OutputL2) :
    Jp f = ContinuousLinearMap.compLpL 2 volume
      (ContinuousLinearMap.compLpL 2 KWSeamm280.muX KWSzaHxJ2282.n2CLM) (J0 f) := rfl

/-- (a) fibre law of `J'`: `N^2` applied to the 262 (b) slice, unconditionally. -/
theorem Jp_fibre (f : KWA3OutputL2.OutputL2) : ∀ᵐ t ∂(volume : Measure ℝ),
    (((Jp f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
        Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) :
        KWSeamm280.X3 → KWA3OutputL2.OutputValue) =ᵐ[KWSeamm280.muX]
      fun x => KWSzaHxJ2282.n2CLM
        ((f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x))) :=
  KWSzaHxJ2282Curry.J2_fibre_law J0 J0_fibre f

/-- (a) tail identity at `J'`: `repOf muX J' f = Pi^T J0 f + i0` (282 `repOf_J2` at `J0`). -/
theorem repOf_Jp (f : KWA3OutputL2.OutputL2) :
    repOf KWSeamm280.muX Jp f = KWSzaHxJ2282.piTRep KWSeamm280.muX J0 f :=
  KWSzaHxJ2282.repOf_J2 KWSeamm280.muX J0 f

/-- hseamE at `J'`, supplied by 291 `hseamE_fhatL` (any `orth`). -/
theorem hseamE_Jp (hC : KWSzaD7251.PlanVV ℂ)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    (orth : KWA3OutputL2.OutputL2 → Prop) :
    KWJoin291.HseamE KWSeamm280.muX orth Jp (KWJoin291.fhatL KWSeamm280.muX hC Jp) :=
  KWJoin291.hseamE_fhatL KWSeamm280.muX hC orth Jp

/-- (b) `sza_of_join_anyJ` at `J'`: the only open inputs are `hC`, separability, the operator
binders `hTH hT hSA hdom`, and `hN`, `hx` (hx stated at `fhatL muX hC J'`). -/
theorem sza_of_join_Jp (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) = KWJoin291.fhatL KWSeamm280.muX hC Jp f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWJoin291.sza_of_join_anyJ d hs hC hTH hT hSA hdom Jp N hN hx

/-- (c) hs-indexed hannihilator adapter at `J'` (binder shape of Bridges171.lean:234-235). -/
theorem hannihilator_Jp (d : KWTargetApproximation.Data) (hC : KWSzaD7251.PlanVV ℂ)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      volume (N f) = 0)
    (hx : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      ∀ ξ : ℝ, ξ ∉ N f → ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) = KWJoin291.fhatL KWSeamm280.muX hC Jp f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  fun _ hs => sza_of_join_Jp d hs hC hTH hT hSA hdom N (hN hs) (hx hs)

end KWJPrime345
