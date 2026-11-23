import KerRealAllSectorsZero804

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixNorm203
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore

set_option maxHeartbeats 400000 in
theorem proj2_norm_sq203 (f : Field) (z : SpatialPoint) :
    ‖proj 2 f z‖^2 = (co 2 0 f z)^2+(co 2 1 f z)^2+(co 2 2 f z)^2+
      (co 2 3 f z)^2+(co 2 4 f z)^2+(co 2 5 f z)^2 := by
  simp only [proj, projValue, KerRealAllSectorsZero804.sectorBasis_2,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [co, KerRealAllSectorsZero804.sectorBasis_2,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp [rt, a, b, KerRealAllSectorsZero804.inner_e,
    inner_smul_right, inner_add_right, inner_neg_right,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    KerRealAllSectorsZero804.e_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  have hr2 : (Real.sqrt 2)⁻¹ ^ 2 = (1/2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hr4 : (Real.sqrt 2)⁻¹ ^ 4 = (1/4 : ℝ) := by
    calc
      _ = ((Real.sqrt 2)⁻¹ ^ 2)^2 := by ring
      _ = _ := by rw [hr2]; norm_num
  ring_nf
  norm_num [hr2, hr4] <;> ring

end KerRealEvenSixNorm203
