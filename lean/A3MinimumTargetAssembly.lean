import A3WeakExistence
import A3BaseInverseConsumer
import A3PhysicalUnique

/-! Finite assembly of the literal minimum target. `BranchGoodAt` is an
explicit intermediate hypothesis, not an analytic theorem or an assertion
of universal boundary regularity. A downstream theorem must supply it from
the actual weak branch. The base inverse is also retained explicitly.
Uniqueness uses the original unweighted physical competitor class. -/
noncomputable section
namespace KWA3MinimumTargetAssembly
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3InverseInterface KWA3BaseInverseConsumer

/-- Branch-specific conversion, with its radius before amplitudes and
completed carriers. This transparent intermediate interface is deliberately
separate from the inverse and from the existence construction. -/
def BranchGoodAt (d : Data) (nu : ℝ) : Prop :=
  ∀ E : ℝ, 0 ≤ E → ∃ rho : ℝ, 0 < rho ∧
    ∀ s : Amplitude, amplitudeSize s < rho → ∀ X : EnergyCarrier nu,
      WeakSolution d nu s X → ‖X‖ ≤ E * amplitudeSize s →
      ∃ v : Correction, Good d nu ((2 + nu) * E) s v

/-- The safeguard does not divide by the possibly zero solution constant.
It is precisely what puts the constructed Good field inside the independent
unweighted uniqueness ball. -/
theorem radius_safeguard (C r rho : ℝ) (hC : 0 ≤ C)
    (hrho : 0 ≤ rho) (hbound : rho ≤ r / (C + 1)) : C * rho ≤ r := by
  have hd : 0 < C + 1 := by linarith
  have hm := (le_div_iff₀ hd).mp hbound
  nlinarith

/-- Actual nonlinear weak existence and actual unweighted uniqueness are
assembled at a selected positive weight. Only the branch-to-Good conversion
is abstract here. All four target constants precede every amplitude. -/
theorem fixed_input_target_constants (d : Data) (hd : ValidData d)
    (hI : KWPackagedScalarImport.I0 d (7 / 4)) (C0 : ℝ)
    (hINV0 : INV d hI.base.smooth 0 C0)
    (hbranch : BranchGoodAt d (selectedWeight (7 / 4) C0)) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 4 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho0 : ℝ, 0 < rho0 ∧
    ∃ r0 : ℝ, 0 < r0 ∧ C * rho0 ≤ r0 ∧
    ∀ s : Amplitude, amplitudeSize s < rho0 →
      ValidGeometry d s ∧ (∃ v : Correction, Good d epsilon C s v) ∧
        Unique d r0 s := by
  let nu := selectedWeight (7 / 4) C0
  obtain ⟨hn,hnq,hgap,hsmall⟩ :=
    selected_weight_bounds (7 / 4) C0 (by norm_num) hINV0.1
  have hinv := KWA3WeightInverse.INV_from_zero d hI.base.smooth nu C0 hINV0 hsmall
  obtain ⟨M,hM,rw,hrw,hw⟩ := KWA3WeakExistence.conditional_weak_solution
    d hd (7 / 4) nu (2 * C0) hI hn.le (by norm_num) (by norm_num) hgap hinv
  obtain ⟨rb,hrb,hgood⟩ := hbranch M hM
  obtain ⟨r0,hr0,ru,hru,hunique⟩ := KWA3PhysicalUnique.uniform_physical_unique
    d hd hI.base C0 hINV0.1.le hINV0.2.1
  let C := (2 + nu) * M
  have hC : 0 ≤ C := mul_nonneg (by dsimp [nu]; linarith) hM
  let rho0 := min rw (min rb (min ru (r0 / (C + 1))))
  have hrho : 0 < rho0 := lt_min hrw (lt_min hrb
    (lt_min hru (div_pos hr0 (by linarith))))
  have hwle : rho0 ≤ rw := min_le_left _ _
  have hrest : rho0 ≤ min rb (min ru (r0 / (C + 1))) := min_le_right _ _
  have hble : rho0 ≤ rb := hrest.trans (min_le_left _ _)
  have hrest' : rho0 ≤ min ru (r0 / (C + 1)) := hrest.trans (min_le_right _ _)
  have hule : rho0 ≤ ru := hrest'.trans (min_le_left _ _)
  have hsafele : rho0 ≤ r0 / (C + 1) := hrest'.trans (min_le_right _ _)
  refine ⟨nu,hn,hnq,C,hC,rho0,hrho,r0,hr0,
    radius_safeguard C r0 rho0 hC hrho.le hsafele,?_⟩
  intro s hs
  obtain ⟨hg,X,hX,hXM⟩ := hw s (hs.le.trans hwle)
  exact ⟨hg,hgood s (hs.trans_le hble) X hX hXM,
    hunique s (hs.le.trans hule)⟩

/-- The literal specification, conditional on explicit scalar, base-inverse,
and branch-regularity suppliers. In particular, ScalarData alone has not
been identified with the stronger packaged scalar input. -/
theorem minimum_target_of_scalar_suppliers (d : Data)
    (hscalar : ValidData d → ScalarData d → KWPackagedScalarImport.I0 d (7 / 4))
    (hsupply : ∀ hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ,
      INV d (hscalar hd hs).base.smooth 0 C0 ∧
        BranchGoodAt d (selectedWeight (7 / 4) C0)) : MinimumKWTarget d := by
  intro hd hs
  obtain ⟨C0,hINV0,hbranch⟩ := hsupply hd hs
  exact fixed_input_target_constants d hd (hscalar hd hs) C0 hINV0 hbranch

end KWA3MinimumTargetAssembly
