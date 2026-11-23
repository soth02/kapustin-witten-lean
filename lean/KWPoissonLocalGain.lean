import KWPoissonWeakDirichlet

noncomputable section
open Filter Set MeasureTheory KWBoxLinear KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWScalarBox
open scoped Topology ContDiff
namespace KWPoisson

/-- Interior regularity of the ordinary Euclidean Poisson equation, localized to open sets
in the physical half-space. It supplies no boundary data and asserts no existence. -/
def LocalGain : Prop :=
  ∀ (O : Set Point), IsOpen O → O ⊆ scalarHalfSpace → ∀ (k : ℕ) (u g : Point → ℝ),
    ContinuousOn u O → ContDiffOn ℝ k g O → WeakOn O u g → ContDiffOn ℝ (k+1 : ℕ) u O

theorem half_gain (h : LocalGain) : PoissonGain :=
  h scalarHalfSpace isOpen_scalarHalfSpace Subset.rfl

private theorem supported_integrable {φ g : Point → ℝ} (hc : HasCompactSupport φ)
    (hg : ContinuousOn g (tsupport φ)) (hz : ∀ x ∉ tsupport φ, g x=0) : Integrable g := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp (hg.integrableOn_compact hc)
  intro p hp
  by_contra hn
  exact hp (hz p hn)

theorem lap_cont_on {O : Set Point} (ho : IsOpen O) {u : Point → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ContinuousOn (classicalLap u) O := by
  intro x hx
  have h1 := (hu.contDiffAt (ho.mem_nhds hx)).fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)
  have h0 := h1.fderiv_right (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 1)
  have hs (v : Point) : ContinuousAt (second v u) x :=
    ((h0.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := v))).continuousAt
  exact (((hs _).add (hs _)).add (hs _)).continuousWithinAt

theorem pointwise {O : Set Point} (ho : IsOpen O) {u g : Point → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hg : ContinuousOn g O) (hw : WeakOn O u g) : EqOn (classicalLap u) g O := by
  let r := fun p => classicalLap u p-g p
  have hr : ContinuousOn r O := (lap_cont_on ho hu).sub hg
  have test (φ : Point → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
      (∫ p, φ p • r p) = 0 := by
    have h2 := hφ.of_le two_le_infty
    let A := fun p => u p*classicalLap φ p-g p*φ p
    let B := fun p => φ p*r p
    have ha : Integrable A := supported_integrable hc
      (((hu.continuousOn.mono hs).mul (lap_cont h2).continuousOn).sub ((hg.mono hs).mul hφ.continuous.continuousOn))
      (fun p hp => by simp [A,lap_zero_off hp,image_eq_zero_of_nmem_tsupport hp])
    have hb : Integrable B := supported_integrable hc (hφ.continuous.continuousOn.mul (hr.mono hs))
      (fun p hp => by simp [B,image_eq_zero_of_nmem_tsupport hp])
    have eq : (fun p => A p - B p) = fun p => u p*classicalLap φ p-φ p*classicalLap u p := by
      funext p; dsimp [A,B,r]; ring
    have he := green_zero (K := O) (by simpa only [ho.interior_eq] using hu) h2 hc (by simpa only [ho.interior_eq] using hs)
    rw [← eq,integral_sub ha hb,show (∫ p, A p)=0 from hw φ h2 hc hs,zero_sub,neg_eq_zero] at he
    simpa only [smul_eq_mul,B] using he
  have hae := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hr.locallyIntegrableOn (μ := volume) ho.measurableSet) test
  have z := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr hae) ho hr continuousOn_const
  exact fun p hp => sub_eq_zero.mp (z hp)

theorem boxes_of_gain (gain : LocalGain) : PoissonBoxes := by
  intro n
  obtain ⟨P⟩ := weak_dirichlet n
  have reg (k : ℕ) (f : Field n) (hf : Reg k f) : Reg (k+1) (P.solve f) :=
    gain _ isOpen_interior (interior_subset.trans (in_half n)) k _ _
      ((lift_cont _).mono interior_subset) hf.neg (P.equation f)
  refine ⟨⟨P.solve,P.stable,fun f => reg 0 f (by
    exact contDiffOn_zero.mpr ((lift_cont _).mono interior_subset)),?_,P.zero_boundary⟩⟩
  intro f hf
  have hc := reg 1 f hf
  refine ⟨hc,fun p hp => ?_⟩
  have he := pointwise isOpen_interior hc ((lift_cont f).mono interior_subset).neg (P.equation f) hp
  linarith

end KWPoisson
