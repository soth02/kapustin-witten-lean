import A3BranchGood

/-! Conditional Lean certification of the ORIGINAL minimum target.
Written086 supplies the actual coercivity and essential-self-adjointness
route to zero annihilator; written087 supplies scalar/interior and repaired
ordinary applications. These written arguments are not Lean certificates.
Every analytic input is exposed below. Good, Unique, a smooth solution and
any of its five boundary conclusions are absent from the hypothesis list.
-/
set_option autoImplicit false
noncomputable section
namespace KWA3ConditionalMinimumTarget
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticCore KWA2CoreSobolev
open KWA3InverseInterface KWA3CoreCoerciveUniqueness KWA3BaseInverseConsumer
open KWA3MinimumTargetAssembly KWA3BranchGood KWA3OrdinaryCalculusImport
open KWA3QuantitativeLocalC0 KWA3EndStaticCoefficient KWA3LinearHolder
open scoped InnerProductSpace

/-- Separate dense-range obligation for the actual unweighted static core.
This is not a proof of its essential-self-adjointness/Fourier justification. -/
def StaticZeroAnnihilator (d : Data) (hs : ScalarSmooth d) : Prop :=
  ∀f : OutputL2,
    (∀u : Correction,∀hu : Core u,⟪f,staticCoreOutput d hs 0 u hu⟫_ℝ=0) → f=0

/-- The target constants and both original conjuncts from named analytic
inputs. Neither a boundary trace nor branch-to-Good is assumed. -/
theorem target_constants_from_named_inputs (d : Data) (hd : ValidData d)
    (hI : KWPackagedScalarImport.I0 d (7/4)) (hgradient : ScaledScalarGradient d)
    (C0 : ℝ) (hC0pos : 0<C0) (hcoercive : CoreLowerBound d hI.base.smooth 0 C0)
    (hannihilator : StaticZeroAnnihilator d hI.base.smooth)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ∀nu : ℝ,∀hn : 0<nu,nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) :
    ∃epsilon : ℝ,0<epsilon ∧ epsilon<1/4 ∧
    ∃C : ℝ,0≤C ∧ ∃rho0 : ℝ,0<rho0 ∧ ∃r0 : ℝ,0<r0 ∧ C*rho0≤r0 ∧
    ∀s : Amplitude,amplitudeSize s<rho0 →
      ValidGeometry d s ∧ (∃v : Correction,Good d epsilon C s v) ∧ Unique d r0 s := by
  have hINV0 : INV d hI.base.smooth 0 C0 := ⟨hC0pos,hcoercive,hannihilator⟩
  obtain ⟨hn,hn4,hgap,_hsmall⟩ := selected_weight_bounds (7/4) C0 (by norm_num) hC0pos
  apply fixed_input_target_constants d hd hI C0 hINV0
  exact branch_good_from_named_inputs d hd (7/4) (selectedWeight (7/4) C0) hI
    hn hn4 (by norm_num) (by norm_num) hgap hC0 hgradient hlinear hSch
    (hsm _ hn hn4) (hORD _)

/-- Exact unchanged MinimumKWTarget: ScalarData and all four constants retain
their original quantifier order. SC, separate coercivity and annihilator,
the four interior estimates and ORD are explicitly supplied. No theorem
here proves that those analytic suppliers hold for an actual scalar d. -/
theorem conditional_minimum_kw_target (d : Data)
    (hSC : ValidData d → ScalarData d → KWPackagedScalarImport.I0 d (7/4))
    (hgradient : ValidData d → ScalarData d → ScaledScalarGradient d)
    (hcoercive : ∀hd : ValidData d,∀hs : ScalarData d,∃C0 : ℝ,0<C0 ∧
      CoreLowerBound d (hSC hd hs).base.smooth 0 C0)
    (hannihilator : ∀hd : ValidData d,∀hs : ScalarData d,
      StaticZeroAnnihilator d (hSC hd hs).base.smooth)
    (hC0 : ClassicalLocalC0) (hlinear : ClassicalLinearHolder)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hsm : ValidData d → ScalarData d → ∀nu : ℝ,∀hn : 0<nu,
      nu<1/4 → SmallInteriorSmoothing d nu hn.le)
    (hORD : ∀nu : ℝ,OrdinaryCalculus nu) : MinimumKWTarget d := by
  intro hd hs
  obtain ⟨C0,hC0pos,hcoerc⟩ := hcoercive hd hs
  exact target_constants_from_named_inputs d hd (hSC hd hs) (hgradient hd hs)
    C0 hC0pos hcoerc (hannihilator hd hs) hC0 hlinear hSch (hsm hd hs) hORD

end KWA3ConditionalMinimumTarget
