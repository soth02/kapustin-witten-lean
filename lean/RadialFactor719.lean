import RadialDerivative719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set
open scoped ContDiff Topology

theorem factorization_at (f : RadialTest) {q : Space} (hq : q ≠ 0) :
    Xi2 f.val q = dR2 (U2 f.val) q + invR (OmegaRadial2 (U2 f.val)) q := by
  rw [dR2_U2_at f hq]
  unfold OmegaRadial2
  rw [Uinv2_U2 f]
  exact Xi2_radial_split hq f.val

theorem factorization (f : RadialTest) :
    Xi2 f.val = dR2 (U2 f.val) + invR (OmegaRadial2 (U2 f.val)) := by
  funext q
  by_cases hq : q = 0
  · subst q
    have hX := test_zero_off_source (XiTest f) source_no_origin
    have hd := test_zero_off_source (dRTest (UTest f)) source_no_origin
    have ho := test_zero_off_source (invRTest (OmegaTest (UTest f))) source_no_origin
    change Xi2 f.val 0 = 0 at hX
    change dR2 (U2 f.val) 0 = 0 at hd
    change invR (OmegaRadial2 (U2 f.val)) 0 = 0 at ho
    change Xi2 f.val 0 = dR2 (U2 f.val) 0 + invR (OmegaRadial2 (U2 f.val)) 0
    rw [hX, hd, ho, add_zero]
  · exact factorization_at f hq

noncomputable instance : Add RadialTest where
  add f g := ⟨f.val + g.val, add_closed f.property g.property⟩

/-- I-FACTOR at the literal source operators and the closed smooth test carrier.
The analytic completed-domain claims are deliberately absent. -/
noncomputable def IFactor : Prop :=
  KWKerRealImports715.RadialFactorization XiTest dRTest OmegaTest UTest invRTest

theorem IFactor_proved : IFactor := by
  intro f
  apply Subtype.ext
  exact factorization f

end KWKerRealRadialClose719
