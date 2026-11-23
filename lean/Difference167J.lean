import ModelC2164J
import MinimumTarget
set_option autoImplicit false
open scoped Topology ContDiff
namespace KWDifference167
open KWCoordinateLaplacian KWTargetApproximation KWEnergyStepC3AK083N361 KWF405Model150
open KWMinimumTarget

abbrev U (d : Data) (j : Fin 2) : Set Point := KWModelC2164.region d j
noncomputable def w (d : Data) (j : Fin 2) (q : Point) : ℝ := d.scalar q - m d j q
noncomputable def V (d : Data) (j : Fin 2) (q : Point) : ℝ :=
  KWPolynomialKWReconstruction.potential (roots d) q * Real.exp (-2 * m d j q)

theorem scalar_c2 (d : Data) (hs : ScalarSmooth d) (j : Fin 2) :
    ContDiffOn ℝ 2 d.scalar (U d j) := by
  exact (hs.of_le (WithTop.coe_le_coe.mpr le_top)).mono (fun q hq => hq.1)

theorem difference_c2 (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) (j : Fin 2) :
    ContDiffOn ℝ 2 (w d j) (U d j) :=
  (scalar_c2 d hs j).sub (KWModelC2164.model_contDiffOn d hd.1 j)

theorem regular1_of_c2 (f : ℝ → ℝ) (t : ℝ) (hf : ContDiffAt ℝ 2 f t) :
    SliceRegular1 f t := by
  constructor
  · exact (hf.eventually (by norm_num)).mono (fun s hs => hs.differentiableAt (by norm_num))
  · exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))

theorem regular_of_c2 (f : Point → ℝ) (q : Point) (hf : ContDiffAt ℝ 2 f q) :
    SliceRegular f q := by
  refine ⟨regular1_of_c2 _ _ ?_, regular1_of_c2 _ _ ?_, regular1_of_c2 _ _ ?_⟩
  · exact hf.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)
  · exact hf.comp q.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  · exact hf.comp q.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

theorem coefficient_nonneg (d : Data) (j : Fin 2) (q : Point) : 0 ≤ V d j q := by
  unfold V KWPolynomialKWReconstruction.potential KWPhysicalJetGeometry.planarPotential
  exact mul_nonneg (Finset.prod_nonneg (fun i hi => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Real.exp_pos _).le

theorem exp_factor (s t : ℝ) : Real.exp (-2*s) = Real.exp (-2*t) * Real.exp (-2*(s-t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem difference_equation (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (h1 : S1 d) (j : Fin 2) (q : Point) (hq : q ∈ U d j) :
    laplacian (w d j) q = V d j q * (1 - Real.exp (-2 * w d j q)) := by
  have hu := h1 q hq.1
  have hm := model_equation d hd j q hq.1 hq.2
  have hr := regular_of_c2 d.scalar q
    ((scalar_c2 d hs j).contDiffAt ((KWModelC2164.region_open d j).mem_nhds hq))
  unfold w
  rw [laplacian_sub hr hm.1]
  unfold scalarResidual at hu
  have hm0 := hm.2
  unfold scalarResidual at hm0
  rw [exp_factor (d.scalar q) (m d j q)] at hu
  unfold V
  nlinarith [hu, hm0]

open KWIdent482 KWNamed454 KWP7Ball459

theorem euclidean_c2 (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) (j : Fin 2) :
    ContDiffOn ℝ 2 (w d j ∘ coords) (coords ⁻¹' U d j) :=
  (difference_c2 d hd hs j).comp coords.contDiff.contDiffOn (fun _ h => h)

theorem euclidean_equation (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (h1 : S1 d) (j : Fin 2) (X : Space) (hX : X ∈ coords ⁻¹' U d j) :
    lap (w d j ∘ coords) X = V d j (coords X) * (1 - Real.exp (-2 * w d j (coords X))) := by
  have ht := KWIdent490.lap_ident (w d j) (coords X) (U d j)
    (KWModelC2164.region_open d j) hX (difference_c2 d hd hs j)
  rw [vec_coords] at ht
  exact ht.trans (difference_equation d hd hs h1 j (coords X) hX)

theorem sign_pos (v t : ℝ) (hv : 0 ≤ v) (ht : 0 < t) :
    0 ≤ v * (1 - Real.exp (-2*t)) := by
  have he : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact mul_nonneg hv (sub_nonneg.mpr he)

theorem sign_neg (v t : ℝ) (hv : 0 ≤ v) (ht : t < 0) :
    v * (1 - Real.exp (-2*t)) ≤ 0 := by
  have he : 1 ≤ Real.exp (-2*t) := Real.one_le_exp_iff.mpr (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr he)

theorem signs_minimal (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (h1 : S1 d) (j : Fin 2) (X : Space) (hX : X ∈ coords ⁻¹' U d j) :
    (0 < w d j (coords X) → 0 ≤ lap (w d j ∘ coords) X) ∧
    (w d j (coords X) < 0 → lap (w d j ∘ coords) X ≤ 0) := by
  rw [euclidean_equation d hd hs h1 j X hX]
  exact ⟨sign_pos _ _ (coefficient_nonneg d j (coords X)),
    sign_neg _ _ (coefficient_nonneg d j (coords X))⟩

/-- Frozen full event, retaining original ValidData and ScalarData guards. -/
theorem actual_difference_sign (d : Data) (hd : ValidData d) (hs : ScalarData d) (j : Fin 2) :
    ContDiffOn ℝ 2 (w d j) (U d j) ∧
    (∀ q ∈ U d j, 0 ≤ V d j q ∧
      laplacian (w d j) q = V d j q * (1 - Real.exp (-2 * w d j q))) ∧
    ContDiffOn ℝ 2 (w d j ∘ coords) (coords ⁻¹' U d j) ∧
    (∀ X ∈ coords ⁻¹' U d j,
      lap (w d j ∘ coords) X = V d j (coords X) * (1 - Real.exp (-2 * w d j (coords X)))) ∧
    (∀ X ∈ coords ⁻¹' U d j,
      (0 < w d j (coords X) → 0 ≤ lap (w d j ∘ coords) X) ∧
      (w d j (coords X) < 0 → lap (w d j ∘ coords) X ≤ 0)) := by
  exact ⟨difference_c2 d hd hs.1 j,
    fun q hq => ⟨coefficient_nonneg d j q, difference_equation d hd hs.1 hs.2.1 j q hq⟩,
    euclidean_c2 d hd hs.1 j, euclidean_equation d hd hs.1 hs.2.1 j,
    signs_minimal d hd hs.1 hs.2.1 j⟩

/-- Product negation supplies the literal negative-function form of C3-SIGN. -/
theorem laplacian_neg_c2 (f : Point → ℝ) (q : Point) (hf : ContDiffAt ℝ 2 f q) :
    laplacian (fun z => -f z) q = -laplacian f q := by
  have hz : SliceRegular (fun _ : Point => (0 : ℝ)) q :=
    regular_of_c2 _ q contDiffAt_const
  have he := laplacian_sub hz (regular_of_c2 f q hf)
  have hzero : laplacian (fun _ : Point => (0 : ℝ)) q = 0 := by
    unfold laplacian xSlice wSlice ySlice
    simp
  simpa only [hzero, zero_sub] using he

theorem c3_sign_literal (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (h1 : S1 d) (j : Fin 2) (X : Space) (hX : X ∈ coords ⁻¹' U d j) :
    (0 < w d j (coords X) → 0 ≤ lap (w d j ∘ coords) X) ∧
    (w d j (coords X) < 0 → 0 ≤ lap (fun Z => -(w d j ∘ coords) Z) X) := by
  have hr := difference_c2 d hd hs j
  have ho := KWModelC2164.region_open d j
  have ha := KWIdent490.lap_ident (fun q => -w d j q) (coords X) (U d j) ho hX hr.neg
  have hb := KWIdent490.lap_ident (w d j) (coords X) (U d j) ho hX hr
  rw [vec_coords, laplacian_neg_c2 _ _ (hr.contDiffAt (ho.mem_nhds hX))] at ha
  rw [vec_coords] at hb
  have hh := signs_minimal d hd hs h1 j X hX
  refine ⟨hh.1, fun h => ?_⟩
  change 0 ≤ lap ((fun q => -w d j q) ∘ coords) X
  rw [ha, ← hb]
  exact neg_nonneg.mpr (hh.2 h)

theorem selected_axis_coefficient (d : Data) (j : Fin 2) (y : ℝ) :
    V d j (center d j, 0, y) = 0 := by
  unfold V
  rw [potential_factorization d j]
  simp [radial2]

end KWDifference167

