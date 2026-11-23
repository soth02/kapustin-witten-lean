import Htail267

/-!
# STATIC-SZA-HX-J2-Lean (job static-sza-hx-j2-lean-282)

Review 270 R1-R5 (orientation ruling dfe6c16d): the 258 tail `tailCLM` is `Pi + i0` with
`Pi = pack o normalize^-1 o unpack`, while 197's `Pi^T` is `N := pack o normalize o unpack`.
The repair `J' := compLpL 2 volume (compLpL 2 muX N^2) o J` is compiled here.

* (a) `nCLM` (= N, bound to `KWA3StaticTimeSplit.normalize`, A3StaticTimeSplit.lean:17-18),
  `n2CLM` (= N^2), `J2 muX J` (= J').
* (b) `J2 muX J` has the literal binder type of `sza_of_d7_seam258` (HtailSeam258.lean:122-124);
  it is a real-linear isometry because `N` is fibrewise isometric (`normalize_pack_norm`).
* (c) `tail_n2`: `tailCLM (N^2 v) = piTCLM v`, with `piTCLM v = N v + i0` (`piTCLM_apply`);
  lifted: `repOf_J2 : repOf muX (J2 muX J) f = piTRep muX J f` (an equality in Lp, hence a.e.).
* (d) `sza_of_d7_seam282`: `sza_of_d7_seam258` at `J2 muX J`, with the seam stated against
  `piTRep muX J f = Pi^T J f + i0` (197's orientation). hx, hN, hTH, hT, hSA, hdom forwarded.
-/

set_option autoImplicit false

noncomputable section

namespace KWSzaHxJ2282

open MeasureTheory
open scoped LinearPMap

/-- Row map of `normalize` (A3StaticTimeSplit.lean:17-18): `(normalize r) i = sigN i`-th row. -/
noncomputable def sigN : Fin 8 → Fin 8 := ![7, 0, 1, 2, 6, 5, 4, 3]
/-- Row signs of `normalize`. -/
noncomputable def epsN : Fin 8 → ℝ := ![1, 1, 1, 1, -1, 1, -1, 1]

/-- `N := pack o normalize o unpack` on `OutputValue` (197's `Pi^T`, review 270 R2). -/
noncomputable def nLin : KWA3OutputL2.OutputValue →ₗ[ℝ] KWA3OutputL2.OutputValue where
  toFun v := KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize (KWA3OutputL2.unpack v))
  map_add' v w := by
    ext ⟨r, k⟩
    fin_cases r <;>
      simp [KWA3OutputL2.pack, KWA3OutputL2.unpack, KWA3StaticTimeSplit.normalize] <;> ring
  map_smul' c v := by
    ext ⟨r, k⟩
    fin_cases r <;>
      simp [KWA3OutputL2.pack, KWA3OutputL2.unpack, KWA3StaticTimeSplit.normalize]

/-- `N` as a continuous real-linear map. -/
noncomputable def nCLM : KWA3OutputL2.OutputValue →L[ℝ] KWA3OutputL2.OutputValue :=
  LinearMap.toContinuousLinearMap nLin

theorem nCLM_apply (v : KWA3OutputL2.OutputValue) (r : Fin 8) (k : Fin 3) :
    nCLM v (r, k) = KWA3StaticTimeSplit.normalize (KWA3OutputL2.unpack v) r k := rfl

/-- `N` is `v (r,k) = epsN r * v (sigN r, k)` rowwise. -/
theorem nCLM_rows (v : KWA3OutputL2.OutputValue) (r : Fin 8) (k : Fin 3) :
    nCLM v (r, k) = epsN r * v (sigN r, k) := by
  rw [nCLM_apply]
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize, KWA3OutputL2.unpack, epsN, sigN]

/-- `N` is fibrewise isometric (from `KWA3StaticTimeSplit.normalize_pack_norm`). -/
theorem nCLM_norm (v : KWA3OutputL2.OutputValue) : ‖nCLM v‖ = ‖v‖ :=
  KWA3StaticTimeSplit.normalize_pack_norm (KWA3OutputL2.unpack v)

/-- `N^2`. -/
noncomputable def n2CLM : KWA3OutputL2.OutputValue →L[ℝ] KWA3OutputL2.OutputValue :=
  nCLM.comp nCLM

theorem n2CLM_norm (v : KWA3OutputL2.OutputValue) : ‖n2CLM v‖ = ‖v‖ := by
  show ‖nCLM (nCLM v)‖ = ‖v‖
  rw [nCLM_norm, nCLM_norm]

/-- A composition operator whose symbol preserves norms preserves the `Lp` norm. -/
theorem norm_compLp_of_isometry {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {p : ENNReal} (L : E →L[ℝ] F) (hL : ∀ x, ‖L x‖ = ‖x‖) (g : Lp E p μ) :
    ‖L.compLp g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [L.coeFn_compLp g] with x hx
  rw [hx, hL]

/-- `compLpL 2 μ L` as a linear isometry, for a norm-preserving symbol `L`. -/
noncomputable def isoOfCompLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ∀ x, ‖L x‖ = ‖x‖) : Lp E 2 μ →ₗᵢ[ℝ] Lp F 2 μ where
  toLinearMap := (ContinuousLinearMap.compLpL 2 μ L).toLinearMap
  norm_map' g := norm_compLp_of_isometry L hL g

/-- The inner fibre operator `compLpL 2 muX N^2` is norm preserving on `L2(X; R24)`. -/
theorem fibre_norm {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (g : Lp KWA3OutputL2.OutputValue 2 μX) :
    ‖ContinuousLinearMap.compLpL 2 μX n2CLM g‖ = ‖g‖ :=
  norm_compLp_of_isometry n2CLM n2CLM_norm g

/-- (a)+(b): `J' := compLpL 2 volume (compLpL 2 muX N^2) o J`, a real-linear isometry in the
literal binder type of `KWSzaHtail258.sza_of_d7_seam258` (HtailSeam258.lean:122-124). -/
noncomputable def J2 {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ)) :
    KWA3OutputL2.OutputL2 →ₗᵢ[ℝ] Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ) :=
  (isoOfCompLp (volume : Measure ℝ) (ContinuousLinearMap.compLpL 2 μX n2CLM) (fibre_norm μX)).comp J

/-- `J2` is literally the card's `J'`. -/
theorem J2_apply {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (f : KWA3OutputL2.OutputL2) :
    J2 μX J f = ContinuousLinearMap.compLpL 2 volume (ContinuousLinearMap.compLpL 2 μX n2CLM) (J f) :=
  rfl

/-- 197's `Pi^T + i0`: `v |-> N v + i0`, i.e. `tailLin sigN epsN` (270 R5 "equivalent Lean-side
repair"). -/
noncomputable def piTCLM : KWA3OutputL2.OutputValue →L[ℝ] KWSzaHtail258.CValue :=
  LinearMap.toContinuousLinearMap (KWSzaHtail258.tailLin sigN epsN)

/-- `piTCLM v = N v + i0` componentwise: bound to `normalize`. -/
theorem piTCLM_apply (v : KWA3OutputL2.OutputValue) (rk : Fin 8 × Fin 3) :
    piTCLM v rk = ((nCLM v rk : ℝ) : ℂ) := by
  obtain ⟨r, k⟩ := rk
  rw [nCLM_rows]
  rfl

/-- (c) fibre identity, 270 R5: `tailCLM o N^2 = Pi^T + i0` on `R24`. -/
theorem tail_n2 (v : KWA3OutputL2.OutputValue) :
    KWSzaHtail258.tailCLM (n2CLM v) = piTCLM v := by
  ext ⟨r, k⟩
  rw [piTCLM_apply]
  exact congrArg (fun x : ℝ => (x : ℂ))
    (KWSzaHtail258.piT_normalize (KWA3OutputL2.unpack (nCLM v)) r k)

/-- (c) on the fibre `L2(X; .)`: `tailFiber o compLpL N^2 = compLpL piTCLM`. -/
theorem tailFiber_n2 {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (g : Lp KWA3OutputL2.OutputValue 2 μX) :
    KWSzaHtail258.tailFiber μX (ContinuousLinearMap.compLpL 2 μX n2CLM g) =
      ContinuousLinearMap.compLpL 2 μX piTCLM g := by
  apply Lp.ext
  filter_upwards [KWSzaHtail258.tailCLM.coeFn_compLp (n2CLM.compLp g), n2CLM.coeFn_compLp g,
    piTCLM.coeFn_compLp g] with x h1 h2 h3
  show (KWSzaHtail258.tailCLM.compLp (n2CLM.compLp g)) x = (piTCLM.compLp g) x
  rw [h1, h2, h3, tail_n2]

/-- 197's represented class `Pi^T J f + i0` in `L2(R; L2(X; C24))`. -/
noncomputable def piTRep {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (f : KWA3OutputL2.OutputL2) : Lp (KWSzaHtail258.Carrier μX) 2 (volume : Measure ℝ) :=
  ContinuousLinearMap.compLpL 2 volume (ContinuousLinearMap.compLpL 2 μX piTCLM) (J f)

/-- (c) lifted: `repOf muX J' f = Pi^T J f + i0` in `Lp` (270 R5). -/
theorem repOf_J2 {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (f : KWA3OutputL2.OutputL2) :
    KWSzaHtail258.repOf μX (J2 μX J) f = piTRep μX J f := by
  apply Lp.ext
  filter_upwards [(KWSzaHtail258.tailFiber μX).coeFn_compLp
      ((ContinuousLinearMap.compLpL 2 μX n2CLM).compLp (J f)),
    (ContinuousLinearMap.compLpL 2 μX n2CLM).coeFn_compLp (J f),
    (ContinuousLinearMap.compLpL 2 μX piTCLM).coeFn_compLp (J f)] with t h1 h2 h3
  show ((KWSzaHtail258.tailFiber μX).compLp
      ((ContinuousLinearMap.compLpL 2 μX n2CLM).compLp (J f))) t =
    ((ContinuousLinearMap.compLpL 2 μX piTCLM).compLp (J f)) t
  rw [h1, h2, h3]
  exact tailFiber_n2 μX _

/-- (c), a.e. form. -/
theorem repOf_J2_ae {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (f : KWA3OutputL2.OutputL2) :
    (KWSzaHtail258.repOf μX (J2 μX J) f : ℝ → KWSzaHtail258.Carrier μX) =ᵐ[volume]
      (piTRep μX J f : ℝ → KWSzaHtail258.Carrier μX) := by
  rw [repOf_J2]

/-- (d) `sza_of_d7_seam258` at `J' = J2 muX J`, with the exists-U seam stated against 197's
`Pi^T J f + i0`. `hN`, `hx` (197, written) and `hTH hT hSA hdom` are forwarded binders. -/
theorem sza_of_d7_seam282 (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX)]
    {T H : KWSzaHtail258.Carrier μX →ₗ.[ℂ] KWSzaHtail258.Carrier μX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (KWSzaHtail258.Carrier μX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = T†.domain)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → KWSzaHtail258.Carrier μX) (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : T†.domain, (x : KWSzaHtail258.Carrier μX) = fhat f ξ ∧
        T† x = (Complex.I * (ξ : ℂ)) • (x : KWSzaHtail258.Carrier μX))
    (hseamE : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∃ U,
      KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U ∧
        fhat f =ᵐ[volume] (U (piTRep μX J f) : ℝ → KWSzaHtail258.Carrier μX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWSzaHtail258.sza_of_d7_seam258 d hs μX hTH hT hSA hdom (J2 μX J) fhat N hN hx
    (fun f hf => by
      obtain ⟨U, hU, h⟩ := hseamE f hf
      exact ⟨U, hU, by rw [repOf_J2]; exact h⟩)

end KWSzaHxJ2282
