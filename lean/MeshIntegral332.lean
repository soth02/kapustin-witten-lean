import Grid332
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
noncomputable section
namespace HRKMesh332
open MeasureTheory Set HRKFiniteRank314

noncomputable def gradEnergy (w : SP → F) (z : SP) : ℝ :=
  ∑ a : Fin 3, ∑ i : S,
    (KWA3StaticSlices.spatialCoordDeriv (fun q => w q i) z a) ^ 2

theorem gradEnergy_nonneg (w : SP → F) (z : SP) : 0 ≤ gradEnergy w z := by
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))

theorem gradEnergy_continuous (w : SP → F) (hw : ContDiff ℝ 1 w) :
    Continuous (gradEnergy w) := by
  exact continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun i _ =>
    (HRKMixed307.spatial_deriv_continuous _ (HRKCell312.component_contDiff w hw i) a).pow 2))

theorem halfOpen_integrable_continuous (R : ℝ) (N : ℕ) (k : Grid N)
    (g : SP → ℝ) (hg : Continuous g) : IntegrableOn g (halfOpenCell R N k) := by
  exact (HRKRKA300.cube_integrable g hg (corner R N k) (ell R N)).congr_set_ae
    (halfOpenCell_ae_closedCell R N k)

theorem uset_integrable_continuous (R : ℝ) (g : SP → ℝ) (hg : Continuous g) :
    IntegrableOn g (KWEnergyRestrict170.Uset R) := by
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))).mono_set (uset_subset_box R)

theorem pnField_at_cell (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (k : Grid N) (z : SP) (hz : z ∈ halfOpenCell R N k) :
    pnField R N w z = mean R N w k := by
  classical
  unfold pnField
  calc
    (∑ j : Grid N, (halfOpenCell R N j).indicator (fun _ => mean R N w j) z) =
        (halfOpenCell R N k).indicator (fun _ => mean R N w k) z := by
      apply Finset.sum_eq_single k
      · intro j _ hne
        have hj : z ∉ halfOpenCell R N j := fun hj =>
          hne (cell_index_unique R hR N hN j k z hj hz)
        exact Set.indicator_of_not_mem hj _
      · simp
    _ = mean R N w k := Set.indicator_of_mem hz _

theorem error_integrable_cell (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : Continuous w) (k : Grid N) :
    IntegrableOn (fun z => ‖w z - pnField R N w z‖ ^ 2) (halfOpenCell R N k) := by
  apply (halfOpen_integrable_continuous R N k
    (fun z => ‖w z - mean R N w k‖ ^ 2) ((hw.sub continuous_const).norm.pow 2)).congr_fun
  · intro z hz
    change ‖w z - mean R N w k‖ ^ 2 = ‖w z - pnField R N w z‖ ^ 2
    rw [pnField_at_cell R hR N hN w k z hz]
  · exact halfOpenCell_measurable R N k

theorem pn_integrable_cell (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (k : Grid N) :
    IntegrableOn (fun z => ‖pnField R N w z‖ ^ 2) (halfOpenCell R N k) := by
  apply (halfOpen_integrable_continuous R N k
    (fun _ => ‖mean R N w k‖ ^ 2) continuous_const).congr_fun
  · intro z hz
    change ‖mean R N w k‖ ^ 2 = ‖pnField R N w z‖ ^ 2
    rw [pnField_at_cell R hR N hN w k z hz]
  · exact halfOpenCell_measurable R N k

theorem grid_integral_eq_sum (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (g : SP → ℝ) (hg : ∀ k : Grid N, IntegrableOn g (halfOpenCell R N k)) :
    (∫ z in ⋃ k : Grid N, halfOpenCell R N k, g z) =
      ∑ k : Grid N, ∫ z in halfOpenCell R N k, g z := by
  classical
  simpa only [tsum_fintype] using integral_iUnion (halfOpenCell_measurable R N)
    (grid_pairwise_disjoint R hR N hN) (integrableOn_finite_iUnion.mpr hg)

theorem component_tsupport_subset (w : SP → F) (i : S) :
    tsupport (fun q => w q i) ⊆ tsupport w := by
  apply closure_mono
  intro q hq
  change w q i ≠ 0 at hq
  change w q ≠ 0
  intro h
  exact hq (by rw [h]; rfl)

theorem gradEnergy_zero_off_uset (R : ℝ) (w : SP → F) (hw : ContDiff ℝ 1 w)
    (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R) (z : SP)
    (hz : z ∉ KWEnergyRestrict170.Uset R) : gradEnergy w z = 0 := by
  have ht : z ∉ tsupport w := fun ht => hz (hs ht)
  have hi (i : S) : z ∉ tsupport (fun q => w q i) :=
    fun h => ht (component_tsupport_subset w i h)
  have hd (a : Fin 3) (i : S) :
      KWA3StaticSlices.spatialCoordDeriv (fun q => w q i) z a = 0 := by
    rw [HRKMixed307.spatial_deriv_fderiv _ (HRKCell312.component_contDiff w hw i),
      fderiv_of_not_mem_tsupport ℝ (hi i)]
    rfl
  simp only [gradEnergy, hd, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]

theorem grid_gradEnergy_eq_uset (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : ContDiff ℝ 1 w)
    (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R) :
    (∫ z in ⋃ k : Grid N, halfOpenCell R N k, gradEnergy w z) =
      ∫ z in KWEnergyRestrict170.Uset R, gradEnergy w z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => gradEnergy_zero_off_uset R w hw hs z
      (fun hu => hz (grid_covers_uset R hR N hN hu))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => gradEnergy_zero_off_uset R w hw hs z hz)]

theorem gradEnergy_integral_le_one (R : ℝ) (w : SP → F) (hw : ContDiff ℝ 1 w)
    (he : KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1) :
    (∫ z in KWEnergyRestrict170.Uset R, gradEnergy w z) ≤ 1 := by
  have hi := uset_integrable_continuous R (gradEnergy w) (gradEnergy_continuous w hw)
  have hn := uset_integrable_continuous R (fun z => ‖w z‖ ^ 2) (hw.continuous.norm.pow 2)
  have hb : (∫ z in KWEnergyRestrict170.Uset R, ‖w z‖ ^ 2) +
      (∫ z in KWEnergyRestrict170.Uset R, gradEnergy w z) ≤ 1 := by
    rw [← integral_add hn hi]
    exact he
  linarith [integral_nonneg (μ := volume.restrict (KWEnergyRestrict170.Uset R))
    (fun z => sq_nonneg ‖w z‖)]

theorem norm_integral_le_one (R : ℝ) (w : SP → F) (hw : ContDiff ℝ 1 w)
    (he : KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1) :
    (∫ z in KWEnergyRestrict170.Uset R, ‖w z‖ ^ 2) ≤ 1 := by
  have hi := uset_integrable_continuous R (gradEnergy w) (gradEnergy_continuous w hw)
  have hn := uset_integrable_continuous R (fun z => ‖w z‖ ^ 2) (hw.continuous.norm.pow 2)
  have hb : (∫ z in KWEnergyRestrict170.Uset R, ‖w z‖ ^ 2) +
      (∫ z in KWEnergyRestrict170.Uset R, gradEnergy w z) ≤ 1 := by
    rw [← integral_add hn hi]
    exact he
  have hnonneg : (0 : ℝ) ≤ ∫ z in KWEnergyRestrict170.Uset R, gradEnergy w z :=
    integral_nonneg (fun z => gradEnergy_nonneg w z)
  linarith

/-- Sum full-cell RK-A after null-face transfer, then restrict the nonnegative error. -/
theorem mesh_error_integral (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : ContDiff ℝ 1 w)
    (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R)
    (he : KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1) :
    (∫ z in KWEnergyRestrict170.Uset R, ‖w z - pnField R N w z‖ ^ 2) ≤
      3 * ell R N ^ 2 := by
  classical
  have herror := error_integrable_cell R hR N hN w hw.continuous
  have hg := halfOpen_integrable_continuous R N (g := gradEnergy w)
  have hgi (k : Grid N) := hg k (gradEnergy_continuous w hw)
  calc
    (∫ z in KWEnergyRestrict170.Uset R, ‖w z - pnField R N w z‖ ^ 2) ≤
        ∫ z in ⋃ k : Grid N, halfOpenCell R N k, ‖w z - pnField R N w z‖ ^ 2 :=
      setIntegral_mono_set (integrableOn_finite_iUnion.mpr herror)
        (Filter.Eventually.of_forall (fun z => sq_nonneg _))
        (Filter.Eventually.of_forall (fun z hz => grid_covers_uset R hR N hN hz))
    _ = ∑ k : Grid N, ∫ z in halfOpenCell R N k, ‖w z - mean R N w k‖ ^ 2 := by
      rw [grid_integral_eq_sum R hR N hN _ herror]
      apply Finset.sum_congr rfl
      intro k _
      exact setIntegral_congr_fun (halfOpenCell_measurable R N k)
        (fun z hz => by rw [pnField_at_cell R hR N hN w k z hz])
    _ ≤ ∑ k : Grid N, 3 * ell R N ^ 2 *
        ∫ z in halfOpenCell R N k, gradEnergy w z :=
      Finset.sum_le_sum (fun k _ => cell_poincare_halfOpen R hR N hN w hw k)
    _ = 3 * ell R N ^ 2 * ∫ z in KWEnergyRestrict170.Uset R, gradEnergy w z := by
      rw [← Finset.mul_sum, ← grid_integral_eq_sum R hR N hN _ hgi,
        grid_gradEnergy_eq_uset R hR N hN w hw hs]
    _ ≤ 3 * ell R N ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (gradEnergy_integral_le_one R w hw he)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (ell R N)))
      simpa only [mul_one] using h

end HRKMesh332
