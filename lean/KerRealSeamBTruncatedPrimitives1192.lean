import KerRealPlanarDbarAssembly1179
import KerRealJoinObjects796
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# J10 seam (b) unit U1b (1192): truncated primitives are C^∞ in `q`, derivative under the integral

Port of accepted Written 1174 PROOF Prop 2 Step 1. For `0 < ε ≤ y` the truncated primitives
`truncR f ε y q = ∫ s in ε..y, co 2 3 f ![q 0, q 1, s]` and `truncI` (sector coefficient `co 2 2`) are C^∞ on `ℝ²`,
and their first partial derivatives are obtained by differentiating under the integral sign.

Route.
* `hasFDerivAt_param1192`: for `F : ℝ² × ℝ → G` that is `C^1` on `univ ×ˢ U` (`U` open, `[[a, b]] ⊆ U`), the map
  `x ↦ ∫ t in a..b, F (x, t)` has derivative `∫ t in a..b, (fderiv F (x, t)) ∘L inl` (Mathlib's
  `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`, constant bound from compactness of
  `closedBall x 1 ×ˢ [[a, b]]`).
* `contDiff_param1192`: induction on `n : ℕ` (generalizing the target space `G`): `C^(n+1)` on `univ ×ˢ U` gives
  `C^n` of the parametric integral; then `contDiff_infty`.
* `scd_eq_partial1192`: the project's totalized coordinate derivative
  `spatialCoordDeriv u z i = deriv (fun s => u (update z i s)) (z i)` equals the partial Fréchet derivative at every
  point of differentiability (here: all of `spatialH`).
`truncR` and `truncI` restate verbatim the premise-free definitions of the 1183 contract (src :40-45);
this module does not import that contract.
-/

set_option autoImplicit false

namespace KerRealSeamBTruncatedPrimitives1192

open MeasureTheory Set Metric
open KWJoinObjects796 KWA3StaticSlices KWA3SliceCore

/-- 1174 PROOF Step 1: `R_ε(q,y) = ∫_ε^y D(q,s) ds` (verbatim 1183 contract `truncR`). -/
noncomputable def truncR (f : Field) (ε y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in ε..y, co 2 3 f (![q 0, q 1, s] : SpatialPoint)

/-- 1174 PROOF Step 1: `I_ε(q,y) = ∫_ε^y Cc(q,s) ds` (verbatim 1183 contract `truncI`). -/
noncomputable def truncI (f : Field) (ε y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in ε..y, co 2 2 f (![q 0, q 1, s] : SpatialPoint)

/-- The integrand of a truncated primitive as a function of `(q, s)`. -/
noncomputable def sliceFun1192 (u : SpatialPoint → ℝ) (x : (Fin 2 → ℝ) × ℝ) : ℝ :=
  u (![x.1 0, x.1 1, x.2] : SpatialPoint)

/-- The partial `x`-derivative field `(x, t) ↦ fderiv F (x, t) ∘L inl` is continuous on each slice `[[a, b]]`. -/
theorem partialSlice_continuousOn1192 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : uIcc a b ⊆ U) (F : (Fin 2 → ℝ) × ℝ → G)
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ U)) (x : Fin 2 → ℝ) :
    ContinuousOn (fun t => (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ)) (uIcc a b) := by
  have hS : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ U) := isOpen_univ.prod hU
  have hF'c : ContinuousOn (fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ))
      (univ ×ˢ U) :=
    ((hF.fderiv_of_isOpen (m := 0) hS (by simp)).clm_comp contDiffOn_const).continuousOn
  exact hF'c.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
    (fun t ht => ⟨mem_univ _, hab ht⟩)

/-- Differentiation under the integral sign on a compact interval inside the open set `U`. -/
theorem hasFDerivAt_param1192 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : uIcc a b ⊆ U) (F : (Fin 2 → ℝ) × ℝ → G)
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ U)) (x₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun x => ∫ t in a..b, F (x, t))
      (∫ t in a..b, (fderiv ℝ F (x₀, t)).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ)) x₀ := by
  have hS : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ U) := isOpen_univ.prod hU
  have hFc : ContinuousOn F (univ ×ˢ U) := hF.continuousOn
  have hF'c : ContinuousOn (fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ))
      (univ ×ˢ U) :=
    ((hF.fderiv_of_isOpen (m := 0) hS (by simp)).clm_comp contDiffOn_const).continuousOn
  have hslice : ∀ x : Fin 2 → ℝ, ContinuousOn (fun t => F (x, t)) (uIcc a b) := fun x =>
    hFc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun t ht => ⟨mem_univ _, hab ht⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hF'c.mono (fun z hz => ⟨mem_univ _, hab hz.2⟩))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x t => F (x, t))
    (F' := fun x t => (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ))
    (bound := fun _ => C) zero_lt_one ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x =>
      ((hslice x).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice x₀).intervalIntegrable
  · exact ((partialSlice_continuousOn1192 hU hab F hF x₀).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht x hx =>
      hC (x, t) ⟨ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht x _ => ?_
    have hmem : (x, t) ∈ univ ×ˢ U := ⟨mem_univ _, hab (uIoc_subset_uIcc ht)⟩
    have hd : DifferentiableAt ℝ F (x, t) :=
      (hF.differentiableOn le_rfl).differentiableAt (hS.mem_nhds hmem)
    exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

/-- C^n of a parametric interval integral, by induction on the order (generalizing the target space). -/
theorem contDiff_param1192 {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : uIcc a b ⊆ U) (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F : (Fin 2 → ℝ) × ℝ → G),
      ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (univ ×ˢ U) →
        ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ t in a..b, F (x, t)) := by
  have hS : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ U) := isOpen_univ.prod hU
  induction n with
  | zero =>
    intro G _ _ _ F hF
    have hF1 : ContDiffOn ℝ 1 F (univ ×ˢ U) := by simpa using hF
    have hdiff : Differentiable ℝ (fun x => ∫ t in a..b, F (x, t)) := fun x =>
      (hasFDerivAt_param1192 hU hab F hF1 x).differentiableAt
    simp only [Nat.cast_zero]
    exact contDiff_zero.2 hdiff.continuous
  | succ n ih =>
    intro G _ _ _ F hF
    have hF1 : ContDiffOn ℝ 1 F (univ ×ˢ U) := hF.of_le (by
      have h : ((1 : ℕ) : WithTop ℕ∞) ≤ (((n + 1 : ℕ) : WithTop ℕ∞) + 1) := by
        exact_mod_cast (by omega : 1 ≤ n + 1 + 1)
      simpa using h)
    have hfd : fderiv ℝ (fun x => ∫ t in a..b, F (x, t)) =
        fun x => ∫ t in a..b, (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ) :=
      funext fun x => (hasFDerivAt_param1192 hU hab F hF1 x).fderiv
    have hF' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
        (fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ)) (univ ×ˢ U) :=
      (hF.fderiv_of_isOpen (m := (n : WithTop ℕ∞) + 1) hS (le_of_eq (by push_cast; rfl))).clm_comp
        contDiffOn_const
    have hrest := ih (fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ)) hF'
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_param1192 hU hab F hF1 x).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · rw [hfd]; exact hrest

/-- `↑n + 1 ≤ ∞` in the smoothness exponents. -/
theorem natAddOne_le_infty1192 (n : ℕ) : ((n : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ((n : WithTop ℕ∞) + 1) = (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
  rw [h]
  exact WithTop.coe_le_coe.2 le_top

/-- The integrand `(q, s) ↦ co 2 k f ![q 0, q 1, s]` is C^∞ on `ℝ² × (0, ∞)` (slice composition as in U4a). -/
theorem coSliceParam_contDiffOn1192 (f : Field) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH) (k : ℕ) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (sliceFun1192 (co 2 k f)) (univ ×ˢ Ioi (0 : ℝ)) := by
  have hL : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : (Fin 2 → ℝ) × ℝ => (![x.1 0, x.1 1, x.2] : SpatialPoint)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp contDiff_fst
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.comp contDiff_fst
    · exact contDiff_snd
  have hmaps : MapsTo (fun x : (Fin 2 → ℝ) × ℝ => (![x.1 0, x.1 1, x.2] : SpatialPoint))
      (univ ×ˢ Ioi (0 : ℝ)) spatialH := by
    intro x hx
    show (0 : ℝ) < (![x.1 0, x.1 1, x.2] : SpatialPoint) 2
    exact hx.2
  have h1 := hf.comp hL.contDiffOn hmaps
  exact h1.inner ℝ contDiffOn_const

/-- The totalized coordinate derivative `spatialCoordDeriv` is the partial Fréchet derivative at points of
differentiability of the slice integrand. -/
theorem scd_eq_partial1192 (u : SpatialPoint → ℝ) (q : Fin 2 → ℝ) (s : ℝ) (j : Fin 2)
    (hd : DifferentiableAt ℝ (sliceFun1192 u) (q, s)) :
    spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) =
      (fderiv ℝ (sliceFun1192 u) (q, s)).comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ)
        (Pi.single j 1) := by
  have hpt : (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) = q j := by
    fin_cases j <;> rfl
  have hfun : (fun t => u (Function.update (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) t)) =
      sliceFun1192 u ∘ (fun t => (Function.update q j t, s)) := by
    funext t
    simp only [Function.comp_apply, sliceFun1192]
    congr 1
    funext i
    fin_cases j <;> fin_cases i <;> first | rfl | simp [Function.update]
  have hβ : HasDerivAt (fun t => (Function.update q j t, s)) ((Pi.single j (1 : ℝ) : Fin 2 → ℝ), (0 : ℝ))
      (q j) :=
    (hasDerivAt_update q j (q j)).prodMk (hasDerivAt_const (q j) s)
  have hF : HasFDerivAt (sliceFun1192 u) (fderiv ℝ (sliceFun1192 u) (q, s)) (Function.update q j (q j), s) := by
    rw [Function.update_eq_self]; exact hd.hasFDerivAt
  show deriv (fun t => u (Function.update (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) t))
      ((![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j)) = _
  rw [hpt, hfun, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  exact (hF.comp_hasDerivAt (q j) hβ).deriv

/-- U1b (1192): truncated primitives are C^∞ in `q`, derivative under the integral (1183 contract `U1b_stmt`). -/
theorem seamB_truncatedPrimitives1192 :
    ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → ∀ ε y : ℝ, 0 < ε → ε ≤ y →
      ContDiff ℝ (↑(⊤ : ℕ∞)) (truncR f ε y) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (truncI f ε y) ∧
      ∀ (q : Fin 2 → ℝ) (j : Fin 2),
        fderiv ℝ (truncR f ε y) q (Pi.single j 1) =
            ∫ s in ε..y, spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) ∧
        fderiv ℝ (truncI f ε y) q (Pi.single j 1) =
            ∫ s in ε..y, spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) := by
  intro f hf ε y hε hεy
  have hU : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hab : uIcc ε y ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hεy]
    exact fun s hs => lt_of_lt_of_le hε hs.1
  have hS : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod hU
  have smooth : ∀ k : ℕ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Fin 2 → ℝ => ∫ t in ε..y, sliceFun1192 (co 2 k f) (x, t)) := by
    intro k
    refine contDiff_infty.2 fun n => ?_
    exact contDiff_param1192 hU hab n (sliceFun1192 (co 2 k f))
      ((coSliceParam_contDiffOn1192 f hf k).of_le (natAddOne_le_infty1192 n))
  have hderiv : ∀ (k : ℕ) (q : Fin 2 → ℝ) (j : Fin 2),
      fderiv ℝ (fun x : Fin 2 → ℝ => ∫ t in ε..y, sliceFun1192 (co 2 k f) (x, t)) q (Pi.single j 1) =
        ∫ s in ε..y, spatialCoordDeriv (co 2 k f) (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) := by
    intro k q j
    have hF1 : ContDiffOn ℝ 1 (sliceFun1192 (co 2 k f)) (univ ×ˢ Ioi (0 : ℝ)) := by
      have h := (coSliceParam_contDiffOn1192 f hf k).of_le (natAddOne_le_infty1192 0)
      simpa using h
    have hD := hasFDerivAt_param1192 hU hab (sliceFun1192 (co 2 k f)) hF1 q
    rw [hD.fderiv, ContinuousLinearMap.intervalIntegral_apply
      ((partialSlice_continuousOn1192 hU hab _ hF1 q).intervalIntegrable) (Pi.single j 1)]
    refine intervalIntegral.integral_congr ?_
    intro s hs
    have hmem : (q, s) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, hab hs⟩
    have hd : DifferentiableAt ℝ (sliceFun1192 (co 2 k f)) (q, s) :=
      (hF1.differentiableOn le_rfl).differentiableAt (hS.mem_nhds hmem)
    exact (scd_eq_partial1192 (co 2 k f) q s j hd).symm
  exact ⟨smooth 3, smooth 2, fun q j => ⟨hderiv 3 q j, hderiv 2 q j⟩⟩

end KerRealSeamBTruncatedPrimitives1192
