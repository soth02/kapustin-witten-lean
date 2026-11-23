import Input2ActualDomain
import Input2PhysicalConjugation

open KWTargetApproximation KWMinimumTarget KWHx644
open scoped LinearPMap ComplexConjugate InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace Input2ActualDomain

theorem adjoint_conjugate (d : Data) (h : ScalarSmooth d) (x : (core d h).adjoint.domain) :
    ∃ hx : conjugateL2 (x:E)∈(core d h).adjoint.domain,
      (core d h).adjoint ⟨conjugateL2 (x:E),hx⟩=conjugateL2 ((core d h).adjoint x) := by
  let T := core d h
  have hd := T_d_dense d h
  have pair (v : T.domain) : ⟪conjugateL2 (T.adjoint x),(v:E)⟫_ℂ=⟪conjugateL2 (x:E),T v⟫_ℂ := by
    obtain ⟨w,rfl⟩ := testEquiv.surjective v
    obtain ⟨hv,hTw⟩ := core_conjugate d h w
    have id := congrArg (starRingEnd ℂ) (LinearPMap.adjoint_isFormalAdjoint hd x (testEquiv (conjugateTest w)))
    rw [hv,hTw,←conjugate_inner,←conjugate_inner,conjugate_twice,conjugate_twice] at id
    exact id
  have hx := LinearPMap.mem_adjoint_domain_of_exists (conjugateL2 (x:E)) ⟨conjugateL2 (T.adjoint x),pair⟩
  exact ⟨hx,LinearPMap.adjoint_apply_eq hd ⟨_,hx⟩ pair⟩

theorem conjugate_defect (d : Data) (h : ScalarSmooth d) (z : ℂ)
    (hz : defect (core d h) (conj z)) : defect (core d h) z := by
  intro x he
  obtain ⟨hx,hv⟩ := adjoint_conjugate d h x
  have hz' := hz ⟨_,hx⟩ (hv.trans ((congrArg conjugateL2 he).trans (conjugate_smul z x)))
  simpa only [conjugate_twice,map_zero] using congrArg conjugateL2 hz'

theorem positive_suffices (d : Data) (hd : ∀ _ : ValidData d, ∀ hs : ScalarData d, defect (core d hs.1) Complex.I) :
    DomainPackage d := by
  apply domain_of_defects
  intro hv hs
  refine ⟨hd hv hs,conjugate_defect d hs.1 _ ?_⟩
  simpa using hd hv hs

theorem defect_of_domain (d : Data) (h : DomainPackage d) (hd : ValidData d) (hs : ScalarData d) :
    defect (core d hs.1) Complex.I := by
  obtain ⟨H,hSA,hTH,hA⟩ := h hd
  have hh := (KWWZAdjEq354.adjoint_eq_of_binders (T_d_dense d hs.1) (hTH hs) hSA (hA hs)).2
  intro x he
  have hz := hh x x
  rw [he,inner_smul_left,inner_smul_right,Complex.conj_I] at hz
  have him : ⟪(x:E),(x:E)⟫_ℂ=0 := by
    have e : Complex.I*⟪(x:E),(x:E)⟫_ℂ=0 := by linear_combination (-1/2:ℂ)*hz
    exact (mul_eq_zero.mp e).resolve_left Complex.I_ne_zero
  exact inner_self_eq_zero.mp him

theorem domain_iff_one_defect (d : Data) : DomainPackage d ↔
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, defect (core d hs.1) Complex.I :=
  ⟨defect_of_domain d,positive_suffices d⟩

theorem annihilator_of_one_defect (d : Data)
    (h : ∀ _hd : ValidData d, ∀ hs : ScalarData d, defect (core d hs.1) Complex.I) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  Input2DomainZeroAnnihilator055.hannihilator_of_dom d (positive_suffices d h)

end Input2ActualDomain
