import Lit536
set_option autoImplicit false
noncomputable section
namespace KWLitLift
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWFmu370

theorem lift_forall {k : ℕ} {X XLit : Set (MState k)} {P : MState k → Prop}
    (h : XLit ⊆ X) (hP : ∀ u ∈ X, P u) : ∀ u ∈ XLit, P u :=
  fun u hu => hP u (h hu)

noncomputable def subtypeInclusion {k : ℕ} {X XLit : Set (MState k)}
    (h : XLit ⊆ X) (u : XLit) : X := ⟨u.1, h u.2⟩

theorem lift_forall_subtype {k : ℕ} {X XLit : Set (MState k)} {P : X → Prop}
    (h : XLit ⊆ X) (hP : ∀ u : X, P u) :
    ∀ u : XLit, P (subtypeInclusion h u) := fun u => hP (subtypeInclusion h u)

theorem lift_forall_submodule {k : ℕ} {S T : Submodule ℝ (MState k)}
    {P : T → Prop} (h : S ≤ T) (hP : ∀ u : T, P u) :
    ∀ u : S, P (Submodule.inclusion h u) := fun u => hP (Submodule.inclusion h u)

/-- Algebraic restriction kernel, bound to accepted Kh through the actual inclusion. -/
noncomputable def restrictedKh {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k))
    (hS : S ≤ HmuSub k mu) : Submodule ℝ S :=
  (Kh k mu).comap (Submodule.inclusion hS)

noncomputable def restrictedQuot {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k))
    (hS : S ≤ HmuSub k mu) : Type := S ⧸ restrictedKh S hS

noncomputable instance {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k)) (hS : S ≤ HmuSub k mu) :
    AddCommGroup (restrictedQuot S hS) := inferInstanceAs (AddCommGroup (S ⧸ restrictedKh S hS))
noncomputable instance {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k)) (hS : S ≤ HmuSub k mu) :
    Module ℝ (restrictedQuot S hS) := inferInstanceAs (Module ℝ (S ⧸ restrictedKh S hS))

noncomputable def restrictedQuotMap {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k))
    (hS : S ≤ HmuSub k mu) : restrictedQuot S hS →ₗ[ℝ] HmuQ k mu :=
  (restrictedKh S hS).mapQ (Kh k mu) (Submodule.inclusion hS) le_rfl

theorem restrictedQuotMap_injective {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k))
    (hS : S ≤ HmuSub k mu) : Function.Injective (restrictedQuotMap S hS) := by
  apply (LinearMap.ker_eq_bot).1
  apply Submodule.ker_liftQ_eq_bot
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero (Kh k mu)).1 hx

theorem restrictedQuotMap_mk {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k))
    (hS : S ≤ HmuSub k mu) (u : S) :
    restrictedQuotMap S hS ((restrictedKh S hS).mkQ u) =
      mkH k mu (Submodule.inclusion hS u) := rfl

/-- Review 396: norm formula lifted through the submodule inclusion, without reproving it. -/
theorem demo396 {k : ℕ} {mu : ℝ} (S : Submodule ℝ (MState k))
    (hS : S ≤ HmuSub k mu) (u : S) :
    ‖mkH k mu (Submodule.inclusion hS u)‖ = hmuNorm k (1/3) mu (u : MState k) :=
  lift_forall_submodule hS (fun v => norm_mkH v) u

/-- Review 419: the exact patch and chart binders remain explicit. -/
theorem demo419 {k : ℕ} {mu : ℝ} {X : Set (MState k)}
    (hX : X ⊆ KWOneSided419.HmuS1 k mu) {Om : Set Point}
    (hOm : KWA3HolderSpace.HeightPatch Om) (hbox : Om ⊆ Q0box k) :
    ∀ v ∈ X, KWA3HolderSpace.WeightedHolderOn Om mu (1/3) (T268 k v) :=
  lift_forall hX (fun _ hv => KWOneSided419.hmuS1_weightedHolder hOm hbox hv)

open KWLit

noncomputable def KhLit (k : ℕ) (mu : ℝ) : Submodule ℝ (HmuSubLit k mu) :=
  restrictedKh (HmuSubLit k mu) (hmuSubLit_le k mu)

abbrev HmuQLit (k : ℕ) (mu : ℝ) := restrictedQuot (HmuSubLit k mu) (hmuSubLit_le k mu)

noncomputable def hmuQLitToHmuQ (k : ℕ) (mu : ℝ) : HmuQLit k mu →ₗ[ℝ] HmuQ k mu :=
  restrictedQuotMap (HmuSubLit k mu) (hmuSubLit_le k mu)

theorem hmuQLitToHmuQ_injective (k : ℕ) (mu : ℝ) : Function.Injective (hmuQLitToHmuQ k mu) :=
  restrictedQuotMap_injective (HmuSubLit k mu) (hmuSubLit_le k mu)

theorem khLit_mem_iff {k : ℕ} {mu : ℝ} (u : HmuSubLit k mu) :
    u ∈ KhLit k mu ↔ T268 k (u : MState k) = 0 := Iff.rfl

theorem lift_forall_quotient {k : ℕ} {mu : ℝ} {P : HmuQ k mu → Prop}
    (hP : ∀ q, P q) : ∀ q : HmuQLit k mu, P (hmuQLitToHmuQ k mu q) :=
  fun q => hP (hmuQLitToHmuQ k mu q)

theorem demo396_literal {k : ℕ} {mu : ℝ} (u : HmuSubLit k mu) :
    ‖mkH k mu (Submodule.inclusion (hmuSubLit_le k mu) u)‖ =
      hmuNorm k (1/3) mu (u : MState k) := demo396 _ _ u

theorem demo419_literal {k : ℕ} {mu : ℝ} {Om : Set Point}
    (hOm : KWA3HolderSpace.HeightPatch Om) (hbox : Om ⊆ Q0box k) :
    ∀ v ∈ HmuS1Lit k mu, KWA3HolderSpace.WeightedHolderOn Om mu (1/3) (T268 k v) :=
  demo419 (hmuS1Lit_subset k mu) hOm hbox

end KWLitLift
