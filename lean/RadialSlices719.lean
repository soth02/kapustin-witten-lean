import RadialClosure719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set
open scoped ContDiff Topology

/-- Angular restriction at a fixed positive radius, in the original fibre frame. -/
noncomputable def radialSlice (R : ℝ) (f : Field) : Sphere → V := fun p => f (R • p.val)

theorem radialSlice_isCore (R : ℝ) (hR : 0 < R) (f : RadialTest) :
    IsCore (radialSlice R f.val) := by
  have hc : Continuous (fun p : Sphere => R • p.val) :=
    continuous_const.smul continuous_subtype_val
  have hsub : tsupport (radialSlice R f.val) ⊆
      (fun p : Sphere => R • p.val) ⁻¹' tsupport f.val := by
    apply closure_minimal _ ((isClosed_tsupport f.val).preimage hc)
    intro p hp
    exact subset_closure hp
  refine ⟨⟨fun q : Space => f.val (R • q),
    f.property.1.comp (contDiff_const.smul contDiff_id), fun _ => rfl⟩,
    HasCompactSupport.of_compactSpace _, ?_⟩
  intro p hp
  have hy := f.property.2.2 (hsub hp)
  change 0 < (R • p.val) 2 at hy
  change 0 < p.val 2
  have hm : 0 < R * p.val 2 := hy
  exact (mul_pos_iff.mp hm).resolve_right (fun h => (not_lt_of_ge hR.le) h.1)
    |>.2

noncomputable def sliceCore (R : ℝ) (hR : 0 < R) (f : RadialTest) : Core :=
  ⟨radialSlice R f.val, radialSlice_isCore R hR f⟩

theorem sliceCore_apply (R : ℝ) (hR : 0 < R) (f : RadialTest) (p : Sphere) :
    (sliceCore R hR f).val p = f.val (R • p.val) := rfl

theorem sliceWitness_north : (sliceCore 1 (by norm_num) radialTestWitness).val north =
    fibreWitness := by
  simpa only [sliceCore_apply, one_smul] using radialWitness_at_north

theorem sliceWitness_nonzero : (sliceCore 1 (by norm_num) radialTestWitness).val ≠ 0 := by
  intro h
  have hn := congrFun h north
  rw [sliceWitness_north] at hn
  exact fibreWitness_ne hn

theorem radialSlice_constant_not_core (R : ℝ) :
    ¬ IsCore (radialSlice R (fun _ : Space => fibreWitness)) :=
  constantSection_not_core

theorem sliceCore_equator (R : ℝ) (hR : 0 < R) (f : RadialTest) :
    (sliceCore R hR f).val equator = 0 := by
  by_contra hn
  exact equator_not_mem ((sliceCore R hR f).property.2.2 (subset_closure hn))

end KWKerRealRadialClose719
