import KnotEquationModel

/-! The exact reduced simple-knot equation. No knot rate, value estimate,
gradient estimate or elliptic input is consumed in this identity. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotEquation
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWKnotValue
open Set Filter
open scoped Topology ContDiff

def region (d : Data) (j : Fin 2) : Set KWCoordinateLaplacian.Point :=
  {p | 0<p.2.2 ∧ 0<KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p}

theorem region_open (d : Data) (j : Fin 2) : IsOpen (region d j) := by
  change IsOpen ({p : KWCoordinateLaplacian.Point | 0<p.2.2} ∩
    {p | 0<KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p})
  exact (isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt continuous_const
      (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.fst.pow 2)))

theorem slice_regular_of_smooth (f : KWCoordinateLaplacian.Point→ℝ)
    (p : KWCoordinateLaplacian.Point) (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f p) :
    SliceRegular f p := by
  have hc : ContDiffAt ℝ 2 f p := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 (g : ℝ→ℝ) (t : ℝ) (hg : ContDiffAt ℝ 2 g t) : SliceRegular1 g t := by
    refine ⟨(hg.eventually (by norm_num)).mono (fun x hx=>hx.differentiableAt (by norm_num)),?_⟩
    have hd : ContDiffAt ℝ 1 (fderiv ℝ g) t := hg.fderiv_right (by norm_num)
    exact (hd.differentiableAt (by norm_num)).clm_apply (differentiableAt_const 1)
  refine ⟨h1 _ _ ?_,h1 _ _ ?_,h1 _ _ ?_⟩
  · exact hc.comp p.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  · exact hc.comp p.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  · exact hc.comp p.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

theorem reference_smooth (d : Data) (j : Fin 2)
    (p : KWCoordinateLaplacian.Point) (hp : p∈region d j) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (reference d j) p := by
  have hy : ContDiffAt ℝ (∞ : WithTop ℕ∞) KWTargetOrdinaryScalar.logHeight p :=
    (contDiff_snd.snd.contDiffAt).log (ne_of_gt hp.1)
  have ho : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (KWTargetOrdinaryScalar.planarLog (center d (Fin.rev j))) p :=
    (show ContDiff ℝ (∞ : WithTop ℕ∞)
      (KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j))) by
        exact ((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.fst.pow 2)).contDiffAt.log (ne_of_gt hp.2)
  have hr : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fullLog (center d j)) p :=
    (show ContDiff ℝ (∞ : WithTop ℕ∞) (fullSquare (center d j)) by
      exact (((contDiff_fst.sub contDiff_const).pow 2).add
        (contDiff_snd.fst.pow 2)).add (contDiff_snd.snd.pow 2)).contDiffAt.log (ne_of_gt (full_square_positive _ _ hp.1))
  exact hy.add (contDiffAt_const.mul (ho.add hr))

theorem reduced_eq_model (d : Data) (j : Fin 2)
    (p : KWCoordinateLaplacian.Point) (hp : p∈region d j) :
    reducedSpatial d j p=d.scalar p-reference d j p := by
  rw [reference_eq_literal d j p hp.1 hp.2]
  rfl

theorem reduced_smooth (d : Data) (j : Fin 2) (hs : ScalarSmooth d)
    (p : KWCoordinateLaplacian.Point) (hp : p∈region d j) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (reducedSpatial d j) p := by
  have hu := hs.contDiffAt ((isOpen_lt continuous_const (by fun_prop) : IsOpen scalarHalfSpace).mem_nhds hp.1)
  apply (hu.sub (reference_smooth d j p hp)).congr_of_eventuallyEq
  filter_upwards [(region_open d j).mem_nhds hp] with q hq
  exact reduced_eq_model d j q hq

theorem laplacian_congr_nhds {f g : KWCoordinateLaplacian.Point→ℝ}
    {p : KWCoordinateLaplacian.Point} (h : f=ᶠ[𝓝 p] g) : laplacian f p=laplacian g p := by
  have hx : xSlice f p=ᶠ[𝓝 p.1] xSlice g p := h.comp_tendsto
    (show Tendsto (fun t:ℝ=>(t,p.2.1,p.2.2)) (𝓝 p.1) (𝓝 p) from
      (continuous_id.prodMk continuous_const).continuousAt.tendsto)
  have hw : wSlice f p=ᶠ[𝓝 p.2.1] wSlice g p := h.comp_tendsto
    ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
  have hy : ySlice f p=ᶠ[𝓝 p.2.2] ySlice g p := h.comp_tendsto
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt.tendsto)
  unfold laplacian
  rw [hx.deriv.deriv_eq,hw.deriv.deriv_eq,hy.deriv.deriv_eq]

theorem potential_factor (d : Data) (j : Fin 2) (p : KWCoordinateLaplacian.Point) :
    KWPolynomialKWReconstruction.potential (roots d) p =
      KWTargetOrdinaryScalar.planarSquare (center d j) p*
      KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p := by
  fin_cases j
  all_goals
    simp [KWPolynomialKWReconstruction.potential,KWPhysicalJetGeometry.planarPotential,
      roots,KWTargetApproximation.center,KWTargetOrdinaryScalar.planarSquare,Fin.prod_univ_succ,mul_comm]

theorem reference_exp (d : Data) (j : Fin 2) (p : KWCoordinateLaplacian.Point)
    (hp : p∈region d j) :
    KWPolynomialKWReconstruction.potential (roots d) p*Real.exp (-2*reference d j p)=
      1/p.2.2^2-1/fullSquare (center d j) p := by
  have hr := full_square_positive (center d j) p hp.1
  have he : reference d j p=Real.log
      (Real.sqrt (KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p)*
        (p.2.2*Real.sqrt (fullSquare (center d j) p))) := by
    rw [Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr hp.2))
      (ne_of_gt (mul_pos hp.1 (Real.sqrt_pos.mpr hr)))]
    exact reference_eq_literal d j p hp.1 hp.2
  rw [he,KWLogResidual.exp_neg_two_log _
    (mul_pos (Real.sqrt_pos.mpr hp.2) (mul_pos hp.1 (Real.sqrt_pos.mpr hr))),
    potential_factor d j p,mul_pow,mul_pow,Real.sq_sqrt hp.2.le,Real.sq_sqrt hr.le]
  have hn := ne_of_gt hp.2
  have hy := ne_of_gt hp.1
  have hnR := ne_of_gt hr
  field_simp
  dsimp [fullSquare,KWTargetOrdinaryScalar.planarSquare]
  ring

theorem reduced_equation (d : Data) (j : Fin 2) (hs : ScalarSmooth d) (hS1 : S1 d)
    (p : KWCoordinateLaplacian.Point) (hy : 0<p.2.2)
    (ho : 0<KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p) :
    SliceRegular (reducedSpatial d j) p ∧
      laplacian (reducedSpatial d j) p=
        (1/p.2.2^2-1/fullSquare (center d j) p)*(1-Real.exp (-2*reducedSpatial d j p)) := by
  have hp : p∈region d j := ⟨hy,ho⟩
  have hu := slice_regular_of_smooth d.scalar p
    (hs.contDiffAt ((isOpen_lt continuous_const (by fun_prop) : IsOpen scalarHalfSpace).mem_nhds hy))
  have href := reference_regular_laplacian d j p hy ho
  have he := hS1 p hy
  have hex : Real.exp (-2*d.scalar p)=Real.exp (-2*reference d j p)*
      Real.exp (-2*reducedSpatial d j p) := by
    rw [←Real.exp_add,reduced_eq_model d j p hp]
    congr 1
    ring
  refine ⟨slice_regular_of_smooth _ p (reduced_smooth d j hs p hp),?_⟩
  have hc : reducedSpatial d j=ᶠ[𝓝 p] (fun q=>d.scalar q-reference d j q) := by
    filter_upwards [(region_open d j).mem_nhds hp] with q hq
    exact reduced_eq_model d j q hq
  rw [laplacian_congr_nhds hc,laplacian_sub hu href.1,href.2]
  change laplacian d.scalar p+_*_=0 at he
  rw [hex,←mul_assoc,reference_exp d j p hp] at he
  simp only [neg_div] at *
  nlinarith

end KWKnotEquation
