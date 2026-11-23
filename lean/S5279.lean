import D7251

/-!
# STATIC-SZA-PLANVV-S5-Lean (job static-sza-planvv-s5-lean-279)

Lean twin of 244 S5 (PROOF.md): uniqueness of kernel-clause unitaries, and `U_K (h·v) = (U_ℂ h)·v`.

* `eq_of_eq_on_integrable`: two continuous additive maps out of `L²(ℝ;E)` that agree on every class with
  an integrable representative agree everywhere (SF-DENS through `MeasureTheory.Lp.induction`:
  indicator constants of finite-measure sets are integrable, the equalizer is closed).
* `planVVKernel_unique`: `PlanVVKernel K U → PlanVVKernel K U' → U = U'`.
* `tensorV v : L²(ℝ;ℂ) →L L²(ℝ;K)`, `h ↦ (t ↦ h t • v)` (`compLpL` of `z ↦ z • v`).
* `planVVKernel_tensor`: `PlanVVKernel ℂ UC → PlanVVKernel K UK → UK (tensorV v h) = tensorV v (UC h)`.
No hypothesis beyond the kernel clauses; no density Prop is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace KWPlanVVS5279

/-- SF-DENS consequence: agreement on integrable classes propagates to all of `L²`. -/
theorem eq_of_eq_on_integrable {E : Type*} [NormedAddCommGroup E] {Y : Type*} [AddCommGroup Y]
    [TopologicalSpace Y] [T2Space Y]
    (F G : MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) → Y)
    (hF : Continuous F) (hG : Continuous G)
    (hFa : ∀ a b, F (a + b) = F a + F b) (hGa : ∀ a b, G (a + b) = G a + G b)
    (h : ∀ g : MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      MeasureTheory.Integrable (g : ℝ → E) → F g = G g) :
    ∀ f, F f = G f := by
  intro f
  refine MeasureTheory.Lp.induction (p := 2) ENNReal.ofNat_ne_top (fun f => F f = G f) ?_ ?_
    (isClosed_eq hF hG) f
  · intro c s hs hμs
    apply h
    rw [MeasureTheory.Lp.simpleFunc.coe_indicatorConst]
    exact MeasureTheory.integrable_indicatorConstLp hs hμs.ne c
  · intro f g hf hg _ hf' hg'
    rw [hFa, hGa, hf', hg']

/-- **244 S5 (uniqueness)**: two unitaries satisfying the kernel clause are equal. -/
theorem planVVKernel_unique (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (U U' : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
        MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (hU : KWSzaD7251.PlanVVKernel K U) (hU' : KWSzaD7251.PlanVVKernel K U') : U = U' :=
  LinearIsometryEquiv.ext (eq_of_eq_on_integrable (fun g => U g) (fun g => U' g)
    U.continuous U'.continuous (map_add U) (map_add U')
    (fun g hg => MeasureTheory.Lp.ext ((hU g hg).trans (hU' g hg).symm)))

/-- `h ↦ h · v`, as a continuous linear map `L²(ℝ;ℂ) → L²(ℝ;K)`. -/
noncomputable def tensorV {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : K) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) →L[ℂ]
      MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  ContinuousLinearMap.compLpL 2 MeasureTheory.volume
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v)

theorem coeFn_tensorV {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : K)
    (h : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    (tensorV v h : ℝ → K) =ᵐ[MeasureTheory.volume] fun t => (h : ℝ → ℂ) t • v := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := MeasureTheory.volume)
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v) h] with t ht
  rw [tensorV, ht]
  simp

/-- **244 S5 (tensor identity)**: `U_K (h · v) = (U_ℂ h) · v` for kernel-clause unitaries. -/
theorem planVVKernel_tensor (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (UC : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
        MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (UK : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
        MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (hC : KWSzaD7251.PlanVVKernel ℂ UC) (hK : KWSzaD7251.PlanVVKernel K UK) (v : K)
    (h : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    UK (tensorV v h) = tensorV v (UC h) := by
  refine eq_of_eq_on_integrable (fun h => UK (tensorV v h)) (fun h => tensorV v (UC h))
    (UK.continuous.comp (tensorV v).continuous) ((tensorV v).continuous.comp UC.continuous)
    (fun a b => by simp only [map_add]) (fun a b => by simp only [map_add]) (fun g hg => ?_) h
  have hTg : MeasureTheory.Integrable ((tensorV v g : _) : ℝ → K) :=
    (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).integrable_comp hg).congr
      (by filter_upwards [coeFn_tensorV v g] with t ht; rw [ht]; simp))
  apply MeasureTheory.Lp.ext
  filter_upwards [hK (tensorV v g) hTg, hC g hg, coeFn_tensorV v (UC g)] with ξ h1 h2 h3
  rw [h1, h3, h2, smul_assoc, ← integral_smul_const]
  congr 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_tensorV v g] with t ht
  rw [ht, smul_assoc]

end KWPlanVVS5279
