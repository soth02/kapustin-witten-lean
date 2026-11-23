import Input2DomainZeroAnnihilator055
import Pairing354
import Input2ClosureAdjoint479
import DeficiencyTheorem1417

open KWTargetApproximation KWMinimumTarget KWHx644
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace Input2ActualDomain

abbrev E := KWSzaHtail258.Carrier KWSeamm280.muX
abbrev Op := E →ₗ.[ℂ] E
abbrev core (d : Data) (h : ScalarSmooth d) : Op := T_d d h

theorem proof_independent (d : Data) (a b : ScalarSmooth d) : core d a=core d b := rfl

theorem closed_graph (d : Data) (h : ScalarSmooth d) :
    (core d h).IsClosable ∧ Dense ((core d h).closure.domain : Set E) ∧
    (core d h).closure.IsClosed ∧ (core d h).closure.adjoint=(core d h).adjoint ∧
    (core d h).closure.IsFormalAdjoint (core d h).closure := by
  let T := core d h
  have hd := T_d_dense d h
  have hcore := KWCorePairing349.le_adjoint d h
  have hc := Input2AdjointGraph479.adjoint_isClosed T hd
  have hcl := hc.isClosable.leIsClosable hcore
  have hd' := hd.mono (LinearPMap.le_closure T).1
  have hA := Input2ClosureAdjoint479.closure_adjoint_eq T hd hcl
  have hL : T.closure ≤ T.adjoint := by
    apply LinearPMap.le_of_le_graph
    rw [←hcl.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hcore) hc
  have hS : T.closure ≤ T.closure.adjoint := hA.symm ▸ hL
  refine ⟨hcl,hd',hcl.closure_isClosed,hA,?_⟩
  intro x y
  let xA : T.closure.adjoint.domain := ⟨x.1,hS.1 x.2⟩
  rw [show T.closure x=T.closure.adjoint xA from hS.2 rfl]
  exact LinearPMap.adjoint_isFormalAdjoint hd' xA y

theorem shifted_closed (d : Data) (h : ScalarSmooth d) (c : ℂ) (hc : c.re=0) (hn : c.im≠0) :
    IsClosed (Set.range (Deficiency1417.shift (core d h).closure c)) := by
  obtain ⟨_,_,hcl,_,hs⟩ := closed_graph d h
  exact Deficiency1417.shifted_range_closed _ hcl hs c hc hn

def defect (T : Op) (c : ℂ) : Prop :=
  ∀ x : T.adjoint.domain, T.adjoint x=c • (x:E) → (x:E)=0

theorem closure_selfAdjoint (d : Data) (h : ScalarSmooth d)
    (hp : defect (core d h) Complex.I) (hm : defect (core d h) (-Complex.I)) :
    IsSelfAdjoint (core d h).closure := by
  obtain ⟨_,hd,hcl,hA,hs⟩ := closed_graph d h
  apply Deficiency1417.isSelfAdjoint_of_closed_deficiency_zero _ hd hcl hs <;> rw [hA] <;> assumption

def DomainPackage (d : Data) : Prop := ∀ _hd : ValidData d, ∃ H : Op, IsSelfAdjoint H ∧
  (∀ h : ScalarData d, core d h.1≤H) ∧ (∀ h : ScalarData d, H.domain=(core d h.1).adjoint.domain)

theorem domain_of_defects (d : Data)
    (h : ∀ _hd : ValidData d, ∀ hs : ScalarData d, defect (core d hs.1) Complex.I ∧
      defect (core d hs.1) (-Complex.I)) : DomainPackage d := by
  intro hd
  classical
  by_cases e : ScalarData d
  · let T := core d e.1
    have hs := closure_selfAdjoint d e.1 (h hd e).1 (h hd e).2
    have hA := (closed_graph d e.1).2.2.2.1
    have eq := (LinearPMap.isSelfAdjoint_def.mp hs).symm.trans hA
    exact ⟨T.closure,hs,fun _ => T.le_closure,fun _ => congrArg LinearPMap.domain eq⟩
  · let J := (ContinuousLinearMap.id ℂ E).toLinearMap.toPMap ⊤
    have hj : J.adjoint=J := by
      simpa only [J,ContinuousLinearMap.adjoint_id] using
        (ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense (ContinuousLinearMap.id ℂ E) (p:=⊤) (by simp))
    exact ⟨J,LinearPMap.isSelfAdjoint_def.mpr hj,fun hs => (e hs).elim,fun hs => (e hs).elim⟩

theorem annihilator_of_defects (d : Data)
    (h : ∀ _hd : ValidData d, ∀ hs : ScalarData d, defect (core d hs.1) Complex.I ∧
      defect (core d hs.1) (-Complex.I)) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  Input2DomainZeroAnnihilator055.hannihilator_of_dom d (domain_of_defects d h)

end Input2ActualDomain
