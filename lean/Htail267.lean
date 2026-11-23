import D7251
import Controls267
import A3StaticTimeSplit

/-!
# STATIC-SZA-HTAIL-SEAM-Lean (job static-sza-htail-seam-lean-258)

* `piTsigma`, `piTeps`: Πᵀ, the inverse of the signed row permutation
  `KWA3StaticTimeSplit.normalize` (A3StaticTimeSplit.lean:17-18); `piT_normalize` checks it.
* `Carrier μX := Lp ℂ²⁴ 2 μX` (the fibre `L²(X;ℂ²⁴)`, `X` an abstract measure space).
* `tailCLM`: `v ↦ Πᵀ v + i0` on `ℝ²⁴ → ℂ²⁴`; `tailFiber` lifts it to `L²(X;·)`; `repOf J` lifts it
  again to `L²(ℝ;·)` after `J`.
* `J` is a BINDER (a real-linear isometry `OutputL2 → L²(ℝ; L²(X;ℝ²⁴))`, dag-hg SEAMM): no Lean
  construction exists (first-test, 251 D7). `tail_injective` proves 241 T5-T7 from it.
* `sza_of_d7_seam258`: `StaticZeroAnnihilator d hs.1` with the exists-U seam (251 D2), without
  `hplan` and without `htail`.
-/

set_option autoImplicit false

noncomputable section

namespace KWSzaHtail258

open scoped LinearPMap

/-- Complex 24-component value space `ℂ²⁴` in the `Fin 8 × Fin 3` frame of `OutputValue`. -/
abbrev CValue := EuclideanSpace ℂ (Fin 8 × Fin 3)

/-- The carrier fibre `L²(X;ℂ²⁴)`. -/
abbrev Carrier {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X) :=
  MeasureTheory.Lp CValue 2 μX

/-- Row map of Πᵀ (inverse of `normalize`). -/
noncomputable def piTsigma : Fin 8 → Fin 8 := ![1, 2, 3, 7, 6, 5, 4, 0]
/-- Row signs of Πᵀ. -/
noncomputable def piTeps : Fin 8 → ℝ := ![1, 1, 1, 1, -1, 1, -1, 1]

/-- Πᵀ inverts the signed permutation `normalize` (A3StaticTimeSplit.lean:17-18), rowwise. -/
theorem piT_normalize (w : KWAlignedAugmentedSource.Value) (r : Fin 8) (k : Fin 3) :
    piTeps r * KWA3StaticTimeSplit.normalize w (piTsigma r) k = w r k := by
  fin_cases r <;> simp [piTeps, piTsigma, KWA3StaticTimeSplit.normalize]

theorem piTsigma_surjective : Function.Surjective piTsigma := by decide

theorem piTeps_ne_zero (r : Fin 8) : piTeps r ≠ 0 := by
  fin_cases r <;> norm_num [piTeps]

/-- Pointwise tail map with arbitrary row map `σ` and signs `ε`: `v ↦ Πᵀ v + i0`. -/
noncomputable def tailLin (σ : Fin 8 → Fin 8) (ε : Fin 8 → ℝ) : KWA3OutputL2.OutputValue →ₗ[ℝ] CValue where
  toFun v := (WithLp.equiv 2 _).symm fun rk => ((ε rk.1 * v (σ rk.1, rk.2) : ℝ) : ℂ)
  map_add' v w := by ext rk; simp [mul_add]
  map_smul' c v := by ext rk; simp; ring

theorem tailLin_apply (σ : Fin 8 → Fin 8) (ε : Fin 8 → ℝ) (v : KWA3OutputL2.OutputValue)
    (rk : Fin 8 × Fin 3) : tailLin σ ε v rk = ((ε rk.1 * v (σ rk.1, rk.2) : ℝ) : ℂ) := rfl

theorem tailLin_injective (σ : Fin 8 → Fin 8) (ε : Fin 8 → ℝ) (hσ : Function.Surjective σ)
    (hε : ∀ r, ε r ≠ 0) : Function.Injective (tailLin σ ε) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  ext ⟨r', k⟩
  obtain ⟨r, rfl⟩ := hσ r'
  have h := congrArg (fun w : CValue => w (r, k)) hv
  simp only [tailLin_apply, Complex.ofReal_eq_zero] at h
  simpa [hε r] using h

/-- The concrete tail `v ↦ Πᵀ v + i0` as a continuous real-linear map. -/
noncomputable def tailCLM : KWA3OutputL2.OutputValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap (tailLin piTsigma piTeps)

theorem tailCLM_injective : Function.Injective tailCLM :=
  tailLin_injective piTsigma piTeps piTsigma_surjective piTeps_ne_zero

/-- A composition operator with injective symbol has zero kernel on `Lp`. -/
theorem compLp_eq_zero {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {p : ENNReal} (L : E →L[ℝ] F) (hL : Function.Injective L)
    (g : MeasureTheory.Lp E p μ) (h0 : L.compLp g = 0) : g = 0 := by
  have h1 : (L.compLp g : α → F) =ᵐ[μ] 0 := by
    rw [h0]; exact MeasureTheory.Lp.coeFn_zero F p μ
  apply MeasureTheory.Lp.ext
  filter_upwards [L.coeFn_compLp g, h1, MeasureTheory.Lp.coeFn_zero E p μ] with x hx1 hx2 hx3
  rw [hx3]
  apply hL
  rw [← hx1, hx2, Pi.zero_apply, Pi.zero_apply, map_zero]

/-- `Πᵀ + i0` on the fibre `L²(X;ℝ²⁴) → L²(X;ℂ²⁴)`. -/
noncomputable def tailFiber {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X) :
    MeasureTheory.Lp KWA3OutputL2.OutputValue 2 μX →L[ℝ] Carrier μX :=
  ContinuousLinearMap.compLpL 2 μX tailCLM

/-- The represented class `rep f = Πᵀ J f + i0 ∈ L²(ℝ; L²(X;ℂ²⁴))`, for a given `J`. -/
noncomputable def repOf {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 μX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (f : KWA3OutputL2.OutputL2) :
    MeasureTheory.Lp (Carrier μX) 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  ContinuousLinearMap.compLpL 2 MeasureTheory.volume (tailFiber μX) (J f)

/-- 241 T5-T7 tail: `Πᵀ J f + i0 = 0 → f = 0`, for any real-linear isometry `J`. -/
theorem tail_injective {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 μX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (f : KWA3OutputL2.OutputL2) (h : repOf μX J f = 0) : f = 0 := by
  have hJ : J f = 0 := compLp_eq_zero (tailFiber μX) (fun a b hab => by
      have := compLp_eq_zero tailCLM tailCLM_injective (a - b)
        (by rw [show tailCLM.compLp (a - b) = tailFiber μX (a - b) from rfl, map_sub]
            exact sub_eq_zero.mpr hab)
      exact sub_eq_zero.mp this) (J f) h
  exact J.injective (hJ.trans (map_zero J).symm)

/-- D7 for hannihilator with the exists-U seam (no `hplan`) and `htail` discharged by
`tail_injective`; `J` is the one new object binder (SEAMM, not a Lean construction). -/
theorem sza_of_d7_seam258 (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    [TopologicalSpace.SeparableSpace (Carrier μX)]
    {T H : Carrier μX →ₗ.[ℂ] Carrier μX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier μX))) (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 μX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → Carrier μX) (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : T†.domain, (x : Carrier μX) = fhat f ξ ∧ T† x = (Complex.I * (ξ : ℂ)) • (x : Carrier μX))
    (hseamE : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∃ U, KWSzaD7251.PlanVVKernel (Carrier μX) U ∧
      fhat f =ᵐ[MeasureTheory.volume] (U (repOf μX J f) : ℝ → Carrier μX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWRehome267.r1_sza_core_exists_seam (KWSzaD7251.StaticOrth d hs.1) hTH hT hSA hdom
    (repOf μX J) fhat N hN hx hseamE (fun f _ => tail_injective μX J f)

end KWSzaHtail258
