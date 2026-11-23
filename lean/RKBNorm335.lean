import MeshIntegral332

set_option autoImplicit false
noncomputable section
namespace HRKNorm335
open MeasureTheory Set HRKFiniteRank314 HRKMesh332
open scoped RealInnerProductSpace

/-- Full closed-cube mean contraction, in the original 24-slot Hilbert norm. -/
theorem closed_cell_contraction (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : Continuous w) (k : Grid N) :
    ell R N ^ 3 * ‖mean R N w k‖ ^ 2 ≤
      ∫ z in closedCell R N k, ‖w z‖ ^ 2 := by
  classical
  have hell := ell_pos R hR N hN
  have hm (i : S) : mean R N w k i = (ell R N ^ 3)⁻¹ *
      (∫ z in HRKRKA300.cube (corner R N k) (ell R N), w z i) := by
    change (ell R N ^ (-3 : ℤ) •
      (∫ z in HRKRKA300.cube (corner R N k) (ell R N), w z)) i = _
    simp only [PiLp.smul_apply, smul_eq_mul, HRKCell312.normalization,
      HRKCell312.integral_component w hw (corner R N k) (ell R N) i]
  have hi (i : S) : IntegrableOn (fun z => (w z i) ^ 2) (closedCell R N k) :=
    HRKRKA300.cube_integrable _ (((EuclideanSpace.proj i).continuous.comp hw).pow 2)
      (corner R N k) (ell R N)
  have hb (i : S) : ell R N ^ 3 * (mean R N w k i) ^ 2 ≤
      ∫ z in closedCell R N k, (w z i) ^ 2 := by
    have h := HRKJoin304.cube_pointwise_mean_bound (fun z => w z i)
      ((EuclideanSpace.proj i).continuous.comp hw) (corner R N k) (ell R N) hell 0
    rw [← hm i] at h
    simp only [zero_sub, neg_sq, sub_zero] at h
    have hscaled := mul_le_mul_of_nonneg_left h (pow_pos hell 3).le
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hell.ne'), one_mul] at hscaled
    exact hscaled
  calc
    ell R N ^ 3 * ‖mean R N w k‖ ^ 2 =
        ∑ i : S, ell R N ^ 3 * (mean R N w k i) ^ 2 := by
      rw [HRKCell312.norm_square, Finset.mul_sum]
    _ ≤ ∑ i : S, ∫ z in closedCell R N k, (w z i) ^ 2 :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ = ∫ z in closedCell R N k, ‖w z‖ ^ 2 := by
      rw [← integral_finset_sum _ (fun i _ => hi i)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => (HRKCell312.norm_square (w z)).symm)

theorem cell_norm_contraction (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : Continuous w) (k : Grid N) :
    (∫ z in halfOpenCell R N k, ‖pnField R N w z‖ ^ 2) ≤
      ∫ z in halfOpenCell R N k, ‖w z‖ ^ 2 := by
  rw [setIntegral_congr_fun (halfOpenCell_measurable R N k)
    (fun z hz => congrArg (fun v : F => ‖v‖ ^ 2) (pnField_at_cell R hR N hN w k z hz))]
  rw [halfOpen_integral_eq_closed, halfOpen_integral_eq_closed, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul]
  change (volume (HRKRKA300.cube (corner R N k) (ell R N))).toReal *
    ‖mean R N w k‖ ^ 2 ≤ _
  rw [HRKJoin304.cube_real_volume _ _ (ell_pos R hR N hN)]
  exact closed_cell_contraction R hR N hN w hw k

theorem grid_norm_eq_uset (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R) :
    (∫ z in ⋃ k : Grid N, halfOpenCell R N k, ‖w z‖ ^ 2) =
      ∫ z in KWEnergyRestrict170.Uset R, ‖w z‖ ^ 2 := by
  have hz (z : SP) (hz : z ∉ KWEnergyRestrict170.Uset R) : ‖w z‖ ^ 2 = 0 := by
    have hwz : w z = 0 := by
      by_contra h
      exact hz (hs (subset_closure h))
    simp only [hwz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z h => hz z (fun hu => h (grid_covers_uset R hR N hN hu))),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

/-- The raw restricted contraction needs continuity and support, not an energy premise. -/
theorem mesh_norm_integral_contraction (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : Continuous w)
    (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R) :
    (∫ z in KWEnergyRestrict170.Uset R, ‖pnField R N w z‖ ^ 2) ≤
      ∫ z in KWEnergyRestrict170.Uset R, ‖w z‖ ^ 2 := by
  classical
  have hp := pn_integrable_cell R hR N hN w
  have hn (k : Grid N) := halfOpen_integrable_continuous R N k
    (fun z => ‖w z‖ ^ 2) (hw.norm.pow 2)
  calc
    (∫ z in KWEnergyRestrict170.Uset R, ‖pnField R N w z‖ ^ 2) ≤
        ∫ z in ⋃ k : Grid N, halfOpenCell R N k, ‖pnField R N w z‖ ^ 2 :=
      setIntegral_mono_set (integrableOn_finite_iUnion.mpr hp)
        (Filter.Eventually.of_forall (fun z => sq_nonneg _))
        (Filter.Eventually.of_forall (fun z hz => grid_covers_uset R hR N hN hz))
    _ = ∑ k : Grid N, ∫ z in halfOpenCell R N k, ‖pnField R N w z‖ ^ 2 :=
      grid_integral_eq_sum R hR N hN _ hp
    _ ≤ ∑ k : Grid N, ∫ z in halfOpenCell R N k, ‖w z‖ ^ 2 :=
      Finset.sum_le_sum (fun k _ => cell_norm_contraction R hR N hN w hw k)
    _ = ∫ z in KWEnergyRestrict170.Uset R, ‖w z‖ ^ 2 := by
      rw [← grid_integral_eq_sum R hR N hN _ hn, grid_norm_eq_uset R hR N hN w hs]

theorem class_norm_sq (R : ℝ) (f : Lp F 2 (mu R)) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂mu R := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => real_inner_self_eq_norm_sq (f z))

theorem pnClass_representative (R : ℝ) (N : ℕ) (w : SP → F) :
    (pnClass R N w : SP → F) =ᵐ[mu R] pnField R N w := by
  unfold pnClass
  exact (pnField_memLp R N w).coeFn_toLp

theorem pnClass_norm_sq (R : ℝ) (N : ℕ) (w : SP → F) :
    ‖pnClass R N w‖ ^ 2 = ∫ z in KWEnergyRestrict170.Uset R, ‖pnField R N w z‖ ^ 2 := by
  rw [class_norm_sq]
  apply integral_congr_ae
  filter_upwards [pnClass_representative R N w] with z hz
  exact congrArg (fun v : F => ‖v‖ ^ 2) hz

/-- The original quantitative telescope, exporting only the norm conclusion. -/
theorem rkB_norm (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R)
    (he : KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1)
    (f : Lp F 2 (mu R)) (hrep : (f : SP → F) =ᵐ[mu R] w) :
    ‖pnClass R N w‖ ≤ 1 := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  have hb := (mesh_norm_integral_contraction R hR N hN w hw.continuous hs).trans
    (norm_integral_le_one R w hw1 he)
  rw [← pnClass_norm_sq R N w] at hb
  nlinarith [norm_nonneg (pnClass R N w)]

end HRKNorm335
