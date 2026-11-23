import KerRealPoissonProfile1050
import KerRealRadialLaplacian1025
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
noncomputable section
namespace KerRealPoissonProfileMass1053
open KWA3StaticSlices KerRealPoissonProfile1050 KerRealRadialLaplacian1025 MeasureTheory

/-- The closed Pi cube `[-1,1]^3`. -/
noncomputable def unitCube1053 : Set SpatialPoint :=
  Set.Icc (fun _ : Fin 3 => (-1 : ℝ)) (fun _ : Fin 3 => (1 : ℝ))

/-- The closed Pi cube `[-2/5,2/5]^3`. -/
noncomputable def smallCube1053 : Set SpatialPoint :=
  Set.Icc (fun _ : Fin 3 => (-2 / 5 : ℝ)) (fun _ : Fin 3 => (2 / 5 : ℝ))

theorem sq_coord_le_radialQ (z : SpatialPoint) (j : Fin 3) : z j ^ 2 ≤ radialQ z :=
  Finset.single_le_sum (f := fun i : Fin 3 => z i ^ 2) (fun i _ => sq_nonneg (z i))
    (Finset.mem_univ j)

theorem radialQ_continuous : Continuous radialQ :=
  continuous_finset_sum _ (fun j _ => (continuous_apply j).pow 2)

theorem profile1045_radialQ_continuous :
    Continuous (fun z : SpatialPoint => profile1045 (radialQ z)) :=
  profile1045_contDiff.continuous.comp radialQ_continuous

/-- Outside the closed cube `[-1,1]^3` the integrand vanishes. -/
theorem profile1045_radialQ_eq_zero_of_not_mem_unitCube (z : SpatialPoint)
    (hz : z ∉ unitCube1053) : profile1045 (radialQ z) = 0 := by
  by_contra hne
  apply hz
  have hlt : radialQ z < 1 := by
    by_contra hge
    exact hne (profile1045_eq_zero_of_one_le (not_lt.mp hge))
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := sq_coord_le_radialQ z j
    show (-1 : ℝ) ≤ z j
    nlinarith
  · have := sq_coord_le_radialQ z j
    show z j ≤ (1 : ℝ)
    nlinarith

theorem profile1045_radialQ_hasCompactSupport :
    HasCompactSupport (fun z : SpatialPoint => profile1045 (radialQ z)) :=
  HasCompactSupport.intro (isCompact_Icc : IsCompact unitCube1053)
    profile1045_radialQ_eq_zero_of_not_mem_unitCube

theorem profile1045_radialQ_integrable :
    Integrable (fun z : SpatialPoint => profile1045 (radialQ z)) :=
  profile1045_radialQ_continuous.integrable_of_hasCompactSupport
    profile1045_radialQ_hasCompactSupport

/-- On the closed cube `[-2/5,2/5]^3`, `radialQ ≤ 12/25`, so the profile equals `1`. -/
theorem profile1045_radialQ_eq_one_of_mem_smallCube (z : SpatialPoint)
    (hz : z ∈ smallCube1053) : profile1045 (radialQ z) = 1 := by
  have hcoord : ∀ j : Fin 3, z j ^ 2 ≤ 4 / 25 := by
    intro j
    have h1 : (-2 / 5 : ℝ) ≤ z j := hz.1 j
    have h2 : z j ≤ (2 / 5 : ℝ) := hz.2 j
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hQ : radialQ z ≤ 12 / 25 := by
    simp only [radialQ, Fin.sum_univ_three]
    linarith [hcoord 0, hcoord 1, hcoord 2]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem volume_unitCube1053_toReal : (volume unitCube1053).toReal = 8 := by
  rw [unitCube1053, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
  simp only [Fin.prod_univ_three]
  norm_num

theorem volume_smallCube1053_toReal : (volume smallCube1053).toReal = 64 / 125 := by
  rw [smallCube1053, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
  simp only [Fin.prod_univ_three]
  norm_num

theorem integral_profile1045_radialQ_le_eight :
    (∫ z : SpatialPoint, profile1045 (radialQ z)) ≤ 8 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := unitCube1053) profile1045_radialQ_eq_zero_of_not_mem_unitCube]
  have hfin : volume unitCube1053 < ⊤ :=
    (isCompact_Icc : IsCompact unitCube1053).measure_lt_top
  calc (∫ z in unitCube1053, profile1045 (radialQ z))
      ≤ ∫ _ in unitCube1053, (1 : ℝ) :=
        setIntegral_mono_on profile1045_radialQ_integrable.integrableOn
          (integrableOn_const.2 (Or.inr hfin)) measurableSet_Icc
          (fun z _ => (profile1045_bounds (radialQ z)).2)
    _ = 8 := by
        rw [setIntegral_const, measureReal_def, volume_unitCube1053_toReal, smul_eq_mul,
          mul_one]

theorem sixtyfour_div_125_le_integral_profile1045_radialQ :
    (64 / 125 : ℝ) ≤ (∫ z : SpatialPoint, profile1045 (radialQ z)) := by
  calc (64 / 125 : ℝ) = ∫ _ in smallCube1053, (1 : ℝ) := by
        rw [setIntegral_const, measureReal_def, volume_smallCube1053_toReal, smul_eq_mul,
          mul_one]
    _ = ∫ z in smallCube1053, profile1045 (radialQ z) :=
        setIntegral_congr_fun measurableSet_Icc
          (fun z hz => (profile1045_radialQ_eq_one_of_mem_smallCube z hz).symm)
    _ ≤ ∫ z : SpatialPoint, profile1045 (radialQ z) :=
        setIntegral_le_integral profile1045_radialQ_integrable
          (Filter.Eventually.of_forall (fun z => (profile1045_bounds (radialQ z)).1))

theorem profile1045_mass :
    Integrable (fun z : SpatialPoint => profile1045 (radialQ z)) ∧
      (64 / 125 : ℝ) ≤ (∫ z : SpatialPoint, profile1045 (radialQ z)) ∧
      (∫ z : SpatialPoint, profile1045 (radialQ z)) ≤ 8 :=
  ⟨profile1045_radialQ_integrable, sixtyfour_div_125_le_integral_profile1045_radialQ,
    integral_profile1045_radialQ_le_eight⟩

end KerRealPoissonProfileMass1053
