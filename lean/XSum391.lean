import LiteralNorm374
import Mathlib.Algebra.Equiv.TransferInstance

noncomputable section
set_option autoImplicit false
namespace KWXSum391

/-- A fresh carrier, with exactly the historical literal membership obligation. -/
structure XSum where
  toLiteral : {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q}

abbrev Literal := {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q}

noncomputable def literalEquiv : XSum ≃ Literal where
  toFun := XSum.toLiteral
  invFun := XSum.mk
  left_inv := fun w => by cases w; rfl
  right_inv := fun _ => rfl

theorem constructor_projection (w : XSum) : XSum.mk w.toLiteral = w := by
  cases w; rfl

theorem projection_constructor (x : Literal) : (XSum.mk x).toLiteral = x := rfl

noncomputable instance instAddCommGroupXSum : AddCommGroup XSum :=
  literalEquiv.addCommGroup

noncomputable instance instModuleXSum : Module Real XSum :=
  literalEquiv.module Real

theorem projection_zero : (0 : XSum).toLiteral = 0 := rfl
theorem projection_add (w v : XSum) : (w + v).toLiteral = w.toLiteral + v.toLiteral := rfl
theorem projection_neg (w : XSum) : (-w).toLiteral = -w.toLiteral := rfl
theorem projection_sub (w v : XSum) : (w - v).toLiteral = w.toLiteral - v.toLiteral := rfl
theorem projection_smul (c : Real) (w : XSum) :
    (c • w).toLiteral = c • w.toLiteral := rfl

noncomputable def literalLinearEquiv : XSum ≃ₗ[Real] Literal where
  toEquiv := literalEquiv
  map_add' := projection_add
  map_smul' := projection_smul

/-- The source group is explicitly the accepted installed sum group.
The local instance only fixes the supplier for this constructor; clients use public inference. -/
noncomputable instance instNormedAddCommGroupXSum : NormedAddCommGroup XSum := by
  letI : NormedAddGroup Literal :=
    KWLiteralNorm374.instNormedAddCommGroupLiteral.toNormedAddGroup
  exact NormedAddCommGroup.induced XSum Literal literalLinearEquiv.toAddEquiv
    literalEquiv.injective

/-- Scalar norm law transported by the unchanged projection. -/
noncomputable instance instNormedSpaceXSum : NormedSpace Real XSum where
  norm_smul_le c w := by
    change ‖c • w.toLiteral‖ ≤ ‖c‖ * ‖w.toLiteral‖
    exact norm_smul_le c w.toLiteral

theorem norm_projection (w : XSum) : ‖w‖ = ‖w.toLiteral‖ := rfl

theorem norm_formula (w : XSum) :
    ‖w‖ = KWXNorm371.N (KWHmu396.Tq 0 0 w.toLiteral.val) +
      ∑ i : Fin 4, KWXNorm371.N (KWXprimeU1.RhoD
        (KWHmu396.Tq 0 0 w.toLiteral.val) i) :=
  KWXNorm371.norm_formula w.toLiteral

end KWXSum391
