import KerRealAllSectorsZero804
import KerRealSectorCurrentElimination899
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

set_option autoImplicit false
noncomputable section
namespace KerRealOddFourCurrent902
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem weight_pos (d : Data) (z : SpatialPoint) : 0 < weight d z :=
  Real.exp_pos _

theorem co_smooth (s : Fin 5) (k : Nat) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (co s k f) spatialH := by
  exact ContDiffOn.inner ℝ hf contDiffOn_const

theorem j4_smooth (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hpsi : PairSmooth (psi d f))
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (j4 d f) spatialH := by
  have hp (k : Fin 2) : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => psi d f z k) spatialH := (contDiffOn_piLp 2).mp hpsi k
  have hc (k : Nat) := co_smooth 3 k f hf
  apply (hu.inv (fun z _ => ne_of_gt (weight_pos d z))).smul
  apply (contDiffOn_piLp 2).mpr
  intro k
  fin_cases k
  · exact ((hp 0).mul (hc 0)).sub ((hp 1).mul (hc 1))
  · exact ((hp 0).mul (hc 1)).add ((hp 1).mul (hc 0))
  · exact ((hp 0).mul (hc 2)).sub ((hp 1).mul (hc 3))

theorem pair_norm_sq (x y : ℝ) : ‖pair x y‖^2 = x^2+y^2 := by
  simp [PiLp.norm_sq_eq_of_L2, pair, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

theorem triple_norm_sq (x y z : ℝ) : ‖triple x y z‖^2 = x^2+y^2+z^2 := by
  simp [PiLp.norm_sq_eq_of_L2, triple, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring

set_option maxHeartbeats 400000 in
theorem proj3_norm_sq (f : Field) (z : SpatialPoint) :
    ‖proj 3 f z‖^2 = (co 3 0 f z)^2+(co 3 1 f z)^2+
      (co 3 2 f z)^2+(co 3 3 f z)^2 := by
  simp only [proj, projValue, KerRealAllSectorsZero804.sectorBasis_3,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [co, KerRealAllSectorsZero804.sectorBasis_3,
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

theorem proj3_expansion (f : Field) (z : SpatialPoint) :
    proj 3 f z = co 3 0 f z • rt (a 1 1) (-a 2 2) +
      (co 3 1 f z • rt (a 1 2) (a 2 1) +
      (co 3 2 f z • rt (a 3 1) (b 0 2) +
        co 3 3 f z • rt (a 3 2) (-b 0 1))) := by
  simp only [proj, projValue, KerRealAllSectorsZero804.sectorBasis_3,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem pair_value_norm_sq (v : PairValue) : ‖v‖^2 = (v 0)^2+(v 1)^2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

theorem j4_norm (d : Data) (f : Field) (z : SpatialPoint) :
    ‖j4 d f z‖ ≤ ‖(weight d z)⁻¹ • psi d f z‖ * ‖proj 3 f z‖ := by
  have hs : ‖triple
      (psi d f z 0*co 3 0 f z-psi d f z 1*co 3 1 f z)
      (psi d f z 0*co 3 1 f z+psi d f z 1*co 3 0 f z)
      (psi d f z 0*co 3 2 f z-psi d f z 1*co 3 3 f z)‖^2
      ≤ (‖psi d f z‖ * ‖proj 3 f z‖)^2 := by
    rw [triple_norm_sq, mul_pow, pair_value_norm_sq, proj3_norm_sq]
    nlinarith [sq_nonneg (psi d f z 0*co 3 3 f z + psi d f z 1*co 3 2 f z)]
  have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs
  simpa only [j4, norm_smul, mul_assoc] using
    mul_le_mul_of_nonneg_left hb (norm_nonneg ((weight d z)⁻¹))

end KerRealOddFourCurrent902
