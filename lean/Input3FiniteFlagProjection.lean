import HordSameMapAlgebra869
open Set
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An algebraic projection onto S can be chosen so as to preserve a second
prescribed subspace Y, even when S and Y intersect. -/
theorem paired (S Y : Submodule ℝ V) :
    ∃ e : V →ₗ[ℝ] V, (∀ x∈S, e x=x) ∧ (∀ x, e x∈S) ∧ ∀ y∈Y, e y∈Y := by
  let I : Submodule ℝ Y := S.comap Y.subtype
  obtain ⟨p,hp⟩ := I.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr I.subtype_injective)
  have pI (u : I) : p (u:Y)=u := LinearMap.ext_iff.mp hp u
  let N := LinearMap.ker p
  let A : (S × N) →ₗ[ℝ] V := S.subtype.coprod (Y.subtype.comp N.subtype)
  have hk : LinearMap.ker A=⊥ := by
    ext w
    rw [Submodule.mem_bot,LinearMap.mem_ker]
    refine ⟨?_,fun h => h ▸ map_zero A⟩
    rcases w with ⟨a,b⟩
    intro h
    change (a:V)+(b.1:V)=0 at h
    have hB : (b.1:V)= -(a:V) := by rw [eq_neg_iff_add_eq_zero,add_comm];exact h
    have hi : b.1∈I := by change (b.1:V)∈S;rw [hB];exact S.neg_mem a.property
    have hz : (⟨b.1,hi⟩:I)=0 := (pI _).symm.trans b.property
    have hby : (b.1:Y)=0 := congrArg Subtype.val hz
    have hb : b=0 := Subtype.ext hby
    subst b
    have ha : a=0 := Subtype.ext (by simpa using h)
    rw [ha];rfl
  obtain ⟨l,hl⟩ := A.exists_leftInverse_of_injective hk
  let e : V →ₗ[ℝ] V := S.subtype.comp ((LinearMap.fst ℝ S N).comp l)
  have eA (w : S × N) : e (A w)=(w.1:V) :=
    congrArg (fun z : S × N => (z.1:V)) (LinearMap.ext_iff.mp hl w)
  refine ⟨e,?_,fun x => (l x).1.property,?_⟩
  · intro x hx
    have he := eA (⟨x,hx⟩,0)
    simpa only [A,LinearMap.coprod_apply,map_zero,add_zero,Submodule.subtype_apply] using he
  · intro y hy
    let u : Y := ⟨y,hy⟩
    let i : I := p u
    let k := u-(i:Y)
    have hk' : k∈N := by
      change p (u-(i:Y))=0
      rw [map_sub,pI,sub_self]
    let w : S × N := (⟨(i.1:V),i.property⟩,⟨k,hk'⟩)
    have hw : A w=y := by
      change (i.1:V)+((u-(i:Y):Y):V)=y
      simp only [Submodule.coe_sub];change (i.1:V)+(y-(i.1:V))=y;abel
    rw [←hw,eA]
    exact i.1.property

/-- A finite increasing flag of source spaces admits one projection onto the
prescribed subspace preserving every level of the flag. -/
theorem finite_projection (Y : Submodule ℝ V) (F : ℕ → Submodule ℝ V) (hF : Monotone F) (N : ℕ) :
    ∃ P : V →ₗ[ℝ] V, (∀ y∈Y, P y=y) ∧ (∀ x, P x∈Y) ∧ ∀ j<N, ∀ x∈F j, P x∈F j := by
  induction N with
  | zero =>
    obtain ⟨P,hP,hY,_⟩ := paired Y ⊥
    exact ⟨P,hP,hY,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨P,hP,hY,hflag⟩ := ih
    obtain ⟨e,eF,eall,eY⟩ := paired (F n) Y
    let Q : V →ₗ[ℝ] V := e.comp (P.comp e) + P.comp (LinearMap.id-e)
    have qval (x : V) : Q x=e (P (e x))+P (x-e x) := rfl
    refine ⟨Q,?_,?_,?_⟩
    · intro y hy
      rw [qval,hP _ (eY _ hy),eF _ (eall _),hP _ (Y.sub_mem hy (eY _ hy))]
      abel
    · intro x
      rw [qval];exact Y.add_mem (eY _ (hY _)) (hY _)
    · intro j hj x hx
      have hjn := Nat.le_of_lt_succ hj
      rw [qval,eF _ (hF hjn hx),sub_self,map_zero,add_zero]
      rcases eq_or_lt_of_le hjn with he|hlt
      · subst j;exact eall _
      · rw [eF _ (hF hjn (hflag j hlt x hx))]
        exact hflag j hlt x hx

end Input3RemoteFlag
