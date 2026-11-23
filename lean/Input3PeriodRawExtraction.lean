import Input3PeriodCarriers
import Input3AllPeriodChartSeparation
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Input3Period

/-- J inverse keeps the eight output rows in physical order, four per packed half. -/
def unpack : St ≃ₗ[ℝ] KWAlignedAugmentedSource.Value where
  toFun v r := if h : r.val<4 then v.1 ⟨r.val,h⟩ else v.2 ⟨r.val-4,by omega⟩
  invFun w := (fun i => w ⟨i.val,by omega⟩,fun i => w ⟨i.val+4,by omega⟩)
  left_inv v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv w := by funext r;fin_cases r <;> rfl
  map_add' v w := by funext i;fin_cases i <;> rfl
  map_smul' c v := by funext i;fin_cases i <;> rfl

def xRep {k : ℕ} (x : X k) : Point → St := Classical.choose x.property
theorem xRep_spec {k : ℕ} (x : X k) :
    ContDiffOn ℝ 1 (xRep x) Slab ∧ PeriodicInterior k (xRep x) ∧ EqOn (xRep x) (Xchart k x) (Q0box k) ∧
    (∃ C : ℝ, 0≤C ∧ RhoBound k C (xRep x) ∧ ∀ i, RhoBound k C (KWXprimeU1.RhoD (xRep x) i)) ∧
    KWXprimeU1.TraceBC (xRep x) := Classical.choose_spec x.property

theorem rep_unique {k : ℕ} {U V : Point → St} (hU : ContinuousOn U Slab) (hV : ContinuousOn V Slab)
    (pU : PeriodicInterior k U) (pV : PeriodicInterior k V) (h : EqOn U V (Q0box k)) : EqOn U V Slab :=
  Input3AllPeriodSeparation.representative_eq hU hV pU pV (fun _ hs l n =>
    Input3AllPeriodSeparation.chart_coefficient_congr h hs l n)

theorem xRep_add {k : ℕ} (x z : X k) : EqOn (xRep (x+z)) (xRep x+xRep z) Slab := by
  obtain ⟨hX,pX,eX,_⟩ := xRep_spec x
  obtain ⟨hZ,pZ,eZ,_⟩ := xRep_spec z
  obtain ⟨hS,pS,eS,_⟩ := xRep_spec (x+z)
  apply rep_unique hS.continuousOn (hX.continuousOn.add hZ.continuousOn) pS
  · intro p hp i;exact congrArg₂ (·+·) (pX p hp i) (pZ p hp i)
  · intro p hp;rw [eS hp];simp only [Xchart,Submodule.coe_add,map_add,Pi.add_apply]
    exact congrArg₂ (·+·) (eX hp).symm (eZ hp).symm

theorem xRep_smul {k : ℕ} (c : ℝ) (x : X k) : EqOn (xRep (c • x)) (c • xRep x) Slab := by
  obtain ⟨hX,pX,eX,_⟩ := xRep_spec x
  obtain ⟨hS,pS,eS,_⟩ := xRep_spec (c • x)
  apply rep_unique hS.continuousOn (hX.continuousOn.const_smul c) pS
  · intro p hp i;exact congrArg (c • ·) (pX p hp i)
  · intro p hp;rw [eS hp];simp only [Xchart,Submodule.coe_smul,map_smul,Pi.smul_apply]
    exact congrArg (c • ·) (eX hp).symm

/-- Keep tangential seams at interior height. Both raw height faces are zero. -/
def IX (k : ℕ) : X k →ₗ[ℝ] MState k where
  toFun x m := if chart k m∈Slab then xRep x (chart k m) else 0
  map_add' x z := by
    funext m;simp only [Pi.add_apply]
    split_ifs with h
    · exact xRep_add x z h
    · simp
  map_smul' c x := by
    funext m;simp only [Pi.smul_apply,RingHom.id_apply]
    split_ifs with h
    · exact xRep_smul c x h
    · simp

/-- The forcing is zero at all tangential seams as well as both height faces. -/
def IF (k : ℕ) : F k →ₗ[ℝ] MSource k where
  toFun f m := if chart k m∈Q0box k then unpack (Fchart k f (chart k m)) else 0
  map_add' f g := by
    funext m;simp only [Pi.add_apply]
    split_ifs with h
    · simp only [Fchart,Submodule.coe_add,map_add,Pi.add_apply]
    · simp
  map_smul' c f := by
    funext m;simp only [Pi.smul_apply,RingHom.id_apply]
    split_ifs with h
    · simp only [Fchart,Submodule.coe_smul,map_smul,Pi.smul_apply]
    · simp

theorem IX_chart {k : ℕ} (x : X k) {p : Point} (hp : p∈Q0box k) :
    IX k x (proj k p (Q0box_y hp))=Xchart k x p := by
  change (if chart k _∈Slab then xRep x (chart k _) else 0)=_
  rw [KWMW268N.chart_proj k hp,if_pos (show p∈Slab from hp.2)]
  exact (xRep_spec x).2.2.1 hp

theorem IF_chart {k : ℕ} (f : F k) {p : Point} (hp : p∈Q0box k) :
    IF k f (proj k p (Q0box_y hp))=unpack (Fchart k f p) := by
  change (if chart k _∈Q0box k then unpack (Fchart k f (chart k _)) else 0)=_
  rw [KWMW268N.chart_proj k hp,if_pos hp]

theorem IX_injective (k : ℕ) : Function.Injective (IX k) := by
  intro x z h
  apply Subtype.ext
  apply Input3AllPeriodSeparation.hmu_eq_of_chart
  intro p hp
  simpa only [IX_chart _ hp] using congrFun h (proj k p (Q0box_y hp))

theorem IF_injective (k : ℕ) : Function.Injective (IF k) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  apply Input3AllPeriodSeparation.fmu_eq_of_chart
  intro p hp
  apply unpack.injective
  simpa only [IF_chart _ hp] using congrFun h (proj k p (Q0box_y hp))

def D (k : ℕ) : Submodule ℝ (MSource k) := LinearMap.range (IF k)

end Input3Period
