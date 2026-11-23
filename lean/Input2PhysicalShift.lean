import Input2OneDefect
open KWTargetApproximation KWMinimumTarget KWHx644 KWHx612
open KWSzaHtail258 KWSeamm280 MeasureTheory
open scoped Topology LinearPMap InnerProductSpace ComplexConjugate
noncomputable section
set_option autoImplicit false
namespace Input2ActualDomain

/-- The action of the original compactly supported test shifted by +i. -/
def plusTest (d : Data) (h : ScalarSmooth d) (w : testSpace) : E :=
  T_d d h (testEquiv w)+Complex.I • (testEquiv w : E)

theorem plus_test_rep (d : Data) (h : ScalarSmooth d) (w : testSpace) :
    (plusTest d h w : X3→CValue)=ᵐ[muX] fun x => KWHx608.action603 d w x+Complex.I • (w.1 x) := by
  unfold plusTest
  filter_upwards [Lp.coeFn_add (T_d d h (testEquiv w)) (Complex.I • (testEquiv w:E)),
    Lp.coeFn_smul Complex.I (testEquiv w:E),T_d_rep d h w,q_rep _ w.2] with x ha hs ht hw
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,ht]
  change _+Complex.I • q _ w.2 x=_
  rw [hw]

theorem plus_graph_norm (d : Data) (h : ScalarSmooth d) (w : testSpace) :
    ‖plusTest d h w‖^2=‖T_d d h (testEquiv w)‖^2+‖(testEquiv w:E)‖^2 := by
  have e := Deficiency1417.shift_norm_sq (core d h) (KWCorePairing349.formal_adjoint d h)
    (-Complex.I) (by simp) (testEquiv w)
  simpa only [Deficiency1417.shift,LinearMap.sub_apply,LinearMap.smul_apply,Submodule.subtype_apply,neg_smul,
    sub_neg_eq_add,norm_neg,Complex.norm_I,one_pow,one_mul,core,plusTest] using e

theorem range_of_tests (d : Data) (h : ScalarSmooth d) :
    Set.range (plusTest d h)=Set.range (Deficiency1417.shift (core d h) (-Complex.I)) := by
  have v (w : testSpace) : Deficiency1417.shift (core d h) (-Complex.I) (testEquiv w)=plusTest d h w := by
    change T_d d h (testEquiv w)-(-Complex.I) • (testEquiv w:E)=_
    rw [neg_smul,sub_neg_eq_add];rfl
  ext z
  constructor
  · rintro ⟨w,rfl⟩;exact ⟨testEquiv w,v w⟩
  · rintro ⟨u,rfl⟩;obtain ⟨w,rfl⟩ := testEquiv.surjective u;exact ⟨w,(v w).symm⟩

theorem dense_plus_iff (d : Data) (h : ScalarSmooth d) : Dense (Set.range (plusTest d h)) ↔ defect (core d h) Complex.I := by
  let T := core d h
  let R := LinearMap.range (Deficiency1417.shift T (-Complex.I))
  have hd := T_d_dense d h
  rw [range_of_tests]
  change Dense (R:Set E) ↔ _
  rw [dense_iff_closure_eq,←Submodule.topologicalClosure_coe]
  have hh : (R.topologicalClosure:Set E)=Set.univ ↔ Rᗮ=⊥ := by
    change (R.topologicalClosure:Set E)=(⊤:Submodule ℂ E) ↔ _
    rw [SetLike.coe_set_eq,Submodule.topologicalClosure_eq_top_iff]
  rw [hh]
  constructor
  · intro hr x hx
    have ho : (x:E)∈Rᗮ := by
      apply (R.mem_orthogonal' _).mpr
      rintro _ ⟨w,rfl⟩
      exact ((Deficiency1417.annihilator_eq_defect T hd (-Complex.I) (x:E)).mpr
        ⟨x.2,by simpa using hx⟩) w
    rwa [hr,Submodule.mem_bot] at ho
  · intro hh'
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨hm,he⟩ := (Deficiency1417.annihilator_eq_defect T hd (-Complex.I) z).mp
      (fun w => (R.mem_orthogonal' _).mp hz _ ⟨w,rfl⟩)
    exact (Submodule.mem_bot ℂ).mpr (hh' ⟨_,hm⟩ (by simpa using he))

theorem hdom_iff_dense_single_shift (d : Data) : DomainPackage d ↔
    ∀ _hd : ValidData d, ∀ h : ScalarData d, Dense (Set.range (plusTest d h.1)) := by
  rw [domain_iff_one_defect]
  exact forall_congr' fun _ => forall_congr' fun hs => (dense_plus_iff d hs.1).symm

end Input2ActualDomain
