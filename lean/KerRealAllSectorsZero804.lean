import KerRealJoinObjects796

-- KerReal step 5, 796 contract unit J13 (completion, v804).
set_option autoImplicit false
namespace KerRealAllSectorsZero804
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace


theorem sectorBasis_0 : sectorBasis 0 = [a 0 0,a 0 1,a 0 2,b 3 0,b 3 1,b 3 2] := rfl
theorem sectorBasis_1 : sectorBasis 1 =
    [rt (b 1 1) (-b 2 2),rt (b 1 2) (b 2 1)] := rfl
theorem sectorBasis_2 : sectorBasis 2 =
    [a 1 0,a 2 0,a 3 0,b 0 0,rt (b 1 1) (b 2 2),rt (b 1 2) (-b 2 1)] := rfl
theorem sectorBasis_3 : sectorBasis 3 =
    [rt (a 1 1) (-a 2 2),rt (a 1 2) (a 2 1),
      rt (a 3 1) (b 0 2),rt (a 3 2) (-b 0 1)] := rfl
theorem sectorBasis_4 : sectorBasis 4 =
    [b 1 0,b 2 0,rt (a 1 1) (a 2 2),rt (a 1 2) (-a 2 1),
      rt (b 0 1) (a 3 2),rt (b 0 2) (-a 3 1)] := rfl

theorem e_apply (t : Fin 2) (i : Fin 4) (k : Fin 3)
    (s : Fin 2 × (Fin 4 × Fin 3)) : e t i k s = if s = (t, (i,k)) then 1 else 0 := rfl

set_option maxHeartbeats 400000 in
theorem inner_e (x : FieldValue) (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    @inner ℝ FieldValue _ x (e t i k) = x (t, (i,k)) := by
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [PiLp.inner_apply, e, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem sum_projValue (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) =
    projValue 0 x + (projValue 1 x + (projValue 2 x + (projValue 3 x + projValue 4 x))) := by
  simp [Fin.sum_univ_succ]

set_option maxHeartbeats 200000 in
theorem resolution_000 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(0,0)) = x (0,(0,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_001 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(0,1)) = x (0,(0,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_002 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(0,2)) = x (0,(0,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_010 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(1,0)) = x (0,(1,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_011 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(1,1)) = x (0,(1,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_012 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(1,2)) = x (0,(1,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_020 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(2,0)) = x (0,(2,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_021 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(2,1)) = x (0,(2,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_022 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(2,2)) = x (0,(2,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_030 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(3,0)) = x (0,(3,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_031 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(3,1)) = x (0,(3,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_032 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (0,(3,2)) = x (0,(3,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_100 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(0,0)) = x (1,(0,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_101 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(0,1)) = x (1,(0,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_102 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(0,2)) = x (1,(0,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_110 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(1,0)) = x (1,(1,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_111 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(1,1)) = x (1,(1,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_112 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(1,2)) = x (1,(1,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_120 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(2,0)) = x (1,(2,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_121 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(2,1)) = x (1,(2,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_122 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(2,2)) = x (1,(2,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_130 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(3,0)) = x (1,(3,0)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_131 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(3,1)) = x (1,(3,1)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



set_option maxHeartbeats 200000 in
theorem resolution_132 (x : FieldValue) :
    (∑ s : Fin 5, projValue s x) (1,(3,2)) = x (1,(3,2)) := by
  rw [sum_projValue]
  simp only [projValue, sectorBasis_0, sectorBasis_1,
    sectorBasis_2, sectorBasis_3, sectorBasis_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, a, b, rt,
    inner_add_right, inner_smul_right, inner_neg_right, inner_e]
  norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    ring_nf <;> norm_num [inv_pow, Real.sq_sqrt] <;> ring



theorem resolution (x : FieldValue) : (∑ s : Fin 5, projValue s x) = x := by
  apply PiLp.ext
  rintro ⟨t, i, k⟩
  fin_cases t <;> fin_cases i <;> fin_cases k
  · exact resolution_000 x
  · exact resolution_001 x
  · exact resolution_002 x
  · exact resolution_010 x
  · exact resolution_011 x
  · exact resolution_012 x
  · exact resolution_020 x
  · exact resolution_021 x
  · exact resolution_022 x
  · exact resolution_030 x
  · exact resolution_031 x
  · exact resolution_032 x
  · exact resolution_100 x
  · exact resolution_101 x
  · exact resolution_102 x
  · exact resolution_110 x
  · exact resolution_111 x
  · exact resolution_112 x
  · exact resolution_120 x
  · exact resolution_121 x
  · exact resolution_122 x
  · exact resolution_130 x
  · exact resolution_131 x
  · exact resolution_132 x

theorem all_sectors_zero796 (f : Field)
    (hz : ∀ s : Fin 5, proj s f =ᵐ[spatialMeasure] 0) :
    f =ᵐ[spatialMeasure] 0 := by
  have h : ∀ᵐ z ∂spatialMeasure, ∀ s : Fin 5, projValue s (f z) = 0 :=
    (MeasureTheory.ae_all_iff).2 hz
  filter_upwards [h] with z hz
  change f z = 0
  calc
    f z = ∑ s : Fin 5, projValue s (f z) := (resolution (f z)).symm
    _ = 0 := by simp [hz]

end KerRealAllSectorsZero804
