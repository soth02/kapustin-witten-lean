import Assembly532
set_option autoImplicit false
noncomputable section
namespace KWE2RhsTwo
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWE2505
open scoped ContDiff Topology

theorem iterated_c1 {f : Point → ℝ}
    (hf : ContDiffOn ℝ 3 f scalarHalfSpace) :
    ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) scalarHalfSpace := by
  intro p hp
  exact ((hf.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)).iteratedFDeriv_right (by norm_num)).contDiffWithinAt

theorem remainder_coord_c1 : ContDiffOn ℝ 1 (remainder coord) scalarHalfSpace := by
  have hc : ContDiffOn ℝ 3 (rhs coord) scalarHalfSpace :=
    (coefficient_smooth.of_le (by exact WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))).neg.mul
      ((contDiffOn_const.mul (coord_smooth.contDiffOn.of_le (by exact WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top)))).exp)
  exact (iterated_c1 hc).sub ((multiplier_c1 coefficient_smooth coord_localCH2).smul
    (iterated_c1 (coord_smooth.contDiffOn.of_le (by exact WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top)))))

theorem rhs_coord_via_new_reduction : LocalCH 2 (rhs coord) :=
  rhs_localCH2_of_remainder_c1 coefficient_smooth coord_localCH2 remainder_coord_c1

theorem coordinate_live :
    coord ((0:ℝ),0,1) ≠ coord ((1:ℝ),0,1) ∧ LocalCH 2 coord ∧ LocalCH 2 (rhs coord) :=
  ⟨coord_nonconstant,coord_localCH2,rhs_coord_via_new_reduction⟩

theorem product_quarter_twin : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ eClosedBall ((1:ℝ),0,1) (1/2), ∀ q ∈ eClosedBall ((1:ℝ),0,1) (1/2),
      ‖coord p*coord p-coord q*coord q‖ ≤ C * (Real.sqrt (sqDist p q))^(1/4:ℝ) := by
  apply c1_holder ((coord_smooth.mul coord_smooth).contDiffOn.of_le (by exact_mod_cast le_top (a := (1:ℕ∞)))) _ (by norm_num)
  exact interior_ball ((1:ℝ),0,1) (by norm_num [scalarHalfSpace])

theorem product_exponent_two_false : ¬ (∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ eClosedBall ((1:ℝ),0,1) (1/2), ∀ q ∈ eClosedBall ((1:ℝ),0,1) (1/2),
      ‖coord p*coord p-coord q*coord q‖ ≤ C * (Real.sqrt (sqDist p q))^(2:ℝ)) := by
  rintro ⟨C,hC,hbound⟩
  let t : ℝ := 1 / (4*(C+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hmul : t*(4*(C+1))=1 := by dsimp [t]; field_simp
  have ht4 : t ≤ 1/4 := by nlinarith
  have hp : ((1+t:ℝ),0,1) ∈ eClosedBall ((1:ℝ),0,1) (1/2) := by
    change (1+t-1)^2+(0-0)^2+(1-1)^2 ≤ (1/2:ℝ)^2
    nlinarith
  have hq : ((1:ℝ),0,1) ∈ eClosedBall ((1:ℝ),0,1) (1/2) := by norm_num [eClosedBall,sqDist]
  have hb := hbound ((1+t:ℝ),0,1) hp ((1:ℝ),0,1) hq
  have hs : sqDist ((1+t:ℝ),0,1) ((1:ℝ),0,1) = t^2 := by simp [sqDist]
  rw [hs, Real.rpow_two, Real.sq_sqrt (sq_nonneg t)] at hb
  change ‖(1+t)*(1+t)-1*1‖ ≤ C*t^2 at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith : 0 ≤ (1+t)*(1+t)-1*1)] at hb
  have hc : C*t < 1 := by nlinarith
  nlinarith [mul_pos ht (sub_pos.mpr hc)]

theorem inherited_exponent_control :
    ¬ (∀ f : Point → ℝ, ContDiffOn ℝ 2 f scalarHalfSpace →
      ∀ a r, 0 < r → eClosedBall a r ⊆ scalarHalfSpace → CHMut2 f (eClosedBall a r)) :=
  exponent_two_clause_false
end KWE2RhsTwo
