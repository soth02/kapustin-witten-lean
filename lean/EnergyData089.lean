/-
Packet 089 frozen DATA module.

Only literal abbreviations for the objects the three lanes and the parent join
share, plus the two facts about the sampled sphere that 088 needs as an input.
Nothing is concluded here: no convergence, no bound, no integrability, no sign.

Conventions (frozen, not to be changed by any dependent module):
* the integration domain is the ORIGINAL unit sphere `sphere (0 : E3) 1` with the
  accepted measure `σplus`; a radius `r > 0` enters only through the sampling map
  `polarR r`, never by changing the domain or the measure;
* every norm/inner product on `ValueVec` is the REAL Hilbert one, never a Pi
  supremum norm;
* `Rst089` keeps BOTH the inverse-height singular block and the bounded 042
  remainder, so `W075 = T089 + Rst089` is definitional (`W075_split089`);
* the signed `gammaFiber` cross term of `E075` is never dropped.
-/
import CompactFinal088
import MixedIntegrability086

set_option autoImplicit false

noncomputable section

namespace KWEnergyData089

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085
open KWValueCarrier KWAngularOperator KWSingular035
open scoped RealInnerProductSpace ENNReal

/-- **The literal sampled sphere at radius `r`**: the set of actual spatial points
the energy at radius `r` looks at.  This is the compact set handed to 088. -/
def C089 (r : ℝ) : Set SpatialPoint := Set.range (fun w : sphere (0 : E3) 1 => polarR r w)

theorem mem_C089 (r : ℝ) (w : sphere (0 : E3) 1) : polarR r w ∈ C089 r := ⟨w, rfl⟩

theorem continuous_sample089 (r : ℝ) :
    Continuous (fun w : sphere (0 : E3) 1 => polarR r w) := by
  refine continuous_pi (fun i => ?_)
  have : Continuous (fun w : sphere (0 : E3) 1 => (r : ℝ) * (w : E3) i) :=
    continuous_const.mul (((continuous_apply i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp continuous_subtype_val)
  simpa [polarR, coords] using this

/-- **The sampled sphere is compact.**  Proved from the continuous sampling map, not
assumed. -/
theorem isCompact_C089 (r : ℝ) : IsCompact (C089 r) :=
  isCompact_range (continuous_sample089 r)

/-- The sampled VALUE of one real component. -/
def V089 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) : ValueVec :=
  valueOutput v r w

/-- The sampled TANGENTIAL jet of one real component. -/
def T089 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) : ValueVec :=
  tangentialTerm (angularOutput v r w)

/-- The remaining, value-driven part of `W075`: the inverse-height singular block
PLUS the accepted bounded 042 remainder.  Both are kept. -/
def Rst089 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) : ValueVec :=
  ((w : E3) 2)⁻¹ • M (w : E3) (valueOutput v r w)
    + KWFull042.R042 (w : E3) (valueOutput v r w)

/-- `W075` splits definitionally into the tangential jet and the value-driven rest. -/
theorem W075_split089 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) :
    W075 v r w = T089 v r w + Rst089 v r w := by
  simp only [W075, S_def, T089, Rst089, add_assoc]

/-- **Uniform convergence on the WHOLE unit sphere**, in the real Hilbert norm of
`ValueVec`.  No compact-set restriction and no pointwise-only weakening. -/
def UnifTo089 (f : ℕ → sphere (0 : E3) 1 → ValueVec) (g : sphere (0 : E3) 1 → ValueVec) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ w : sphere (0 : E3) 1, ‖f N w - g w‖ < ε

/-- A uniform sup bound for one sampled family. -/
def SupBound089 (g : sphere (0 : E3) 1 → ValueVec) (B : ℝ) : Prop :=
  ∀ w : sphere (0 : E3) 1, ‖g w‖ ≤ B

end KWEnergyData089
