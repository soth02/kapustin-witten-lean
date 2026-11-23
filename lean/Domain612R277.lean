import Quotient612R277
set_option autoImplicit false
noncomputable section
namespace KWHx612
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608
open scoped ContDiff

theorem test_add (v w : X3 → CValue) (hv : Test603 v) (hw : Test603 w) :
    Test603 (v + w) := by
  refine ⟨hv.1.add hw.1, hv.2.1.add hw.2.1, ?_⟩
  exact tsupport_add.trans (Set.union_subset hv.2.2 hw.2.2)

theorem test_smul (c : ℂ) (v : X3 → CValue) (hv : Test603 v) :
    Test603 (c • v) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun x => c • v x)
    exact hv.1.const_smul c
  · exact hv.2.1.smul_left
  · exact (tsupport_smul_subset_right (fun _ => c) v).trans hv.2.2

noncomputable def testSpace : Submodule ℂ (X3 → CValue) where
  carrier := {v | Test603 v}
  zero_mem' := test_zero603
  add_mem' := fun hv hw => test_add _ _ hv hw
  smul_mem' := fun c _ hv => test_smul c _ hv

noncomputable def qLinear : testSpace →ₗ[ℂ] Carrier muX where
  toFun v := q v.val v.property
  map_add' v w := (test_memLp v.val v.property).toLp_add (test_memLp w.val w.property)
  map_smul' c v := (test_memLp v.val v.property).toLp_const_smul c

theorem test_eq_of_ae_eq (v w : X3 → CValue) (hv : Test603 v) (hw : Test603 w)
    (he : v =ᵐ[muX] w) : v = w := by
  have hopen : IsOpen {x : X3 | 0 < x 2} := isOpen_lt continuous_const (continuous_apply 2)
  have hon := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure X3)) he hopen
    hv.1.continuous.continuousOn hw.1.continuous.continuousOn
  funext x
  by_cases hx : 0 < x 2
  · exact hon hx
  · have hv0 : v x = 0 := by
        by_contra hn
        exact hx (hv.2.2 (subset_closure hn))
    have hw0 : w x = 0 := by
        by_contra hn
        exact hx (hw.2.2 (subset_closure hn))
    exact hv0.trans hw0.symm

theorem qLinear_injective : Function.Injective qLinear := by
  intro v w h
  apply Subtype.ext
  exact test_eq_of_ae_eq _ _ v.property w.property ((q_eq_iff v.val w.val v.property w.property).mp h)

noncomputable def physicalDomain : Submodule ℂ (Carrier muX) := LinearMap.range qLinear

theorem mem_physicalDomain (a : Carrier muX) :
    a ∈ physicalDomain ↔ ∃ v : testSpace, qLinear v = a := Iff.rfl

theorem actionLp_wellDefined (d : KWTargetApproximation.Data)
    (v w : X3 → CValue) (hv : Test603 v) (hw : Test603 w)
    (hcv : ActionContinuous608 d v) (hcw : ActionContinuous608 d w)
    (he : q v hv = q w hw) : actionLp d v hv hcv = actionLp d w hw hcw := by
  have h := test_eq_of_ae_eq v w hv hw ((q_eq_iff v w hv hw).mp he)
  subst w
  rfl
end KWHx612
