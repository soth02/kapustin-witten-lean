import A3TransportedOrdinaryCutoff
import A3TransportedOrdinaryRegularity

noncomputable section
set_option maxHeartbeats 0
namespace KWA3TransportedOrdinaryIteration
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWAlignedAugmentedSource KWQuadraticEnergy KWA1Operator KWA1BackgroundInteraction
open KWA3HolderSpace KWA3HolderWeight KWA3HolderRows KWA3GrowthIteration
open KWA3StaticCommutator
open KWA3OrdinaryParametrix KWA3OrdinaryStep KWA3OrdinaryIteration
open KWA3TransportedOrdinaryAlgebra KWA3TransportedOrdinaryCutoff
open KWA3TransportedOrdinaryRegularity KWA3GaugeActualFirstJets KWA3RotationPhysical
open KWA4NahmPhysicalConnection Set

/-- The generic four-source consumer needs a linear row equation, not a
claim that the transported residual is another nonlinear background source. -/
theorem linear_improvement (R u W : Correction) (e : Output)
    (lambda gamma beta a mu : ℝ) (outer region inner : Set Point)
    (P : LocalOrdinaryParametrix R lambda gamma outer inner)
    (c : OrdinaryCutoff outer inner gamma) (hsub : outer ⊆ region)
    (hopen : IsOpen (halfSpace \ region))
    (hlo : lambda < mu) (hhi : mu < 1)
    (hu : ∀p∈region,p∈halfSpace → DifferentiableAt ℝ (correctionValue u) p)
    (he : ∀p∈region,p∈halfSpace → physicalLinear R u p =
      -e p-quadraticOutput u p+boundedInteraction (correctionValue W p) (correctionValue u p))
    (hdomain : OrdinaryDomainData outer lambda (scalarMultiply c.chi u))
    (hsource : WeightedHolderOn outer (beta-2) gamma e)
    (hbackground : WeightedHolderOn outer (beta-1) gamma (correctionValue W))
    (hcurrent : WeightedHolderOn outer a gamma (correctionValue u))
    (h0 : mu ≤ beta-1) (h1 : mu ≤ 2*a+1)
    (h2 : mu ≤ a+beta) (h3 : mu ≤ a+1) :
    WeightedHolderOn inner mu gamma (correctionValue u) := by
  have hs0 : SupportedInHalfSpace outer (sourceCut c.chi e) := by
    intro p hp ho
    simp [sourceCut,c.supported p hp ho]
  have hs1 : SupportedInHalfSpace outer (localizedQuadratic c.chi u) := by
    intro p hp ho
    simp [localizedQuadratic,c.supported p hp ho]
  have hs2 : SupportedInHalfSpace outer (differenceCut c.chi W u) := by
    intro p hp ho
    simp [differenceCut,c.supported p hp ho]
  have hs3 := (four_sources_supported outer inner gamma c 0 0 u).2.2.2
  have f0 := weightedHolder_neg (weightedHolder_cutoff P.outer_height c.holder hsource)
  have f1 := quadratic_holder u P.outer_height c.holder hcurrent
  have f2 : WeightedHolderOn outer (a+beta-1) gamma (differenceCut c.chi W u) := by
    have h := weightedHolder_cutoff P.outer_height c.holder
      (weightedHolder_bilinear P.outer_height boundedInteraction hbackground hcurrent)
    convert h using 1
    ring
  have f3 := commutator_holder u P.outer_height c.gradient_holder hcurrent
  have lo0 := weightedHolder_lower_weight P.outer_height
    (by linarith only [h0] : mu-1 ≤ beta-2) P.gamma_pos P.gamma_le_one f0
  have lo1 := weightedHolder_lower_weight P.outer_height
    (by linarith only [h1] : mu-1 ≤ 2*a) P.gamma_pos P.gamma_le_one f1
  have lo2 := weightedHolder_lower_weight P.outer_height
    (by linarith only [h2] : mu-1 ≤ a+beta-1) P.gamma_pos P.gamma_le_one f2
  have lo3 := weightedHolder_lower_weight P.outer_height
    (by linarith only [h3] : mu-1 ≤ a) P.gamma_pos P.gamma_le_one f3
  have out := four_term_gain R (scalarMultiply c.chi u) lambda gamma mu outer inner P
    hlo hhi hdomain _ _ _ _ hs0 hs1 hs2 hs3 lo0 lo1 lo2 lo3
    (localized_linear_equation R u W e outer region inner gamma c hsub hopen hu he)
  apply weightedHolder_congrOn out
  intro p hp
  change (c.chi p • u.1 p,c.chi p • u.2 p)=(u.1 p,u.2 p)
  rw [c.equals_one p hp,one_smul,one_smul]

theorem linear_finite_iteration (R u W : Correction) (e : Output)
    (nu beta gamma : ℝ) (patch : ℕ → Set Point) (N : ℕ)
    (P : FixedOrdinaryCalculus R (-1+nu/2) gamma patch N)
    (c : ∀i : Fin N,OrdinaryCutoff (patch i.val) (patch (i.val+1)) gamma)
    (hnu : 0<nu) (hb : beta<2) (hgap : 3/2+nu<beta)
    (hopen : IsOpen (halfSpace \ patch 0))
    (hu : ∀p∈patch 0,p∈halfSpace → DifferentiableAt ℝ (correctionValue u) p)
    (he : ∀p∈patch 0,p∈halfSpace → physicalLinear R u p =
      -e p-quadraticOutput u p+boundedInteraction (correctionValue W p) (correctionValue u p))
    (hdomain : ∀i : Fin N,OrdinaryDomainData (patch i.val) (-1+nu/2)
      (scalarMultiply (c i).chi u))
    (hsource : WeightedHolderOn (patch 0) (beta-2) gamma e)
    (hbackground : WeightedHolderOn (patch 0) (beta-1) gamma (correctionValue W))
    (hstart : WeightedHolderOn (patch 0) (-1+nu) gamma (correctionValue u)) :
    ∀n≤N,WeightedHolderOn (patch n) (weightAt nu n) gamma (correctionValue u) := by
  intro n hn
  induction n with
  | zero => simpa only [weight_zero nu (by linarith)] using hstart
  | succ n ih =>
    have hnN : n<N := by omega
    have hc := ih (by omega : n≤N)
    have hw := iteration_window nu beta hnu hb hgap (n+1)
    have hex := source_weight_bounds nu beta (weightAt nu n) hnu hgap
      (weight_above_minus_one nu hnu n)
    rw [←weight_succ] at hex
    exact linear_improvement R u W e (-1+nu/2) gamma beta (weightAt nu n)
      (weightAt nu (n+1)) (patch n) (patch 0) (patch (n+1))
      (fixedLocalMap P n hnN) (c ⟨n,hnN⟩) (patch_subset_start P n hnN.le) hopen
      hw.2.1 hw.2.2 hu he (hdomain ⟨n,hnN⟩)
      (weightedHolder_mono hsource (patch_subset_start P n hnN.le))
      (weightedHolder_mono hbackground (patch_subset_start P n hnN.le)) hc
      hex.1 hex.2.1 hex.2.2.1 hex.2.2.2

/-- Actual original solved field and residual, normalized only on ordinary
patches. Fixed-parametrix existence, each localized domain, source/background
Holder bounds and initial Holder entry remain explicit application inputs.
No nonlinear equation for a transformed background is postulated. -/
theorem small_actual_transported_half_order (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀B v : Correction,∀nu beta gamma : ℝ,∀patch : ℕ → Set Point,
      0<nu → beta<2 → 3/2+nu<beta →
      IsOpen (halfSpace \ patch 0) →
      (∀p∈patch 0,boundaryPoint p∈physicalOrdinary d s) →
      SmoothCorrection B → SmoothCorrection v →
      EqOn (augmentedSource B v) 0 halfSpace →
      ∀_P : FixedOrdinaryCalculus standardReference (-1+nu/2) gamma patch (capIndex nu),
      ∀c : (∀i : Fin (capIndex nu),OrdinaryCutoff (patch i.val) (patch (i.val+1)) gamma),
      (∀i : Fin (capIndex nu),OrdinaryDomainData (patch i.val) (-1+nu/2)
        (scalarMultiply (c i).chi (normalizeCorrection d s v))) →
      WeightedHolderOn (patch 0) (beta-2) gamma (transportedResidual d s B) →
      WeightedHolderOn (patch 0) (beta-1) gamma (correctionValue (transportedDifference d s B)) →
      WeightedHolderOn (patch 0) (-1+nu) gamma (correctionValue (normalizeCorrection d s v)) →
      WeightedHolderOn (patch (capIndex nu)) (1/2) gamma
        (correctionValue (normalizeCorrection d s v)) := by
  obtain ⟨re,hre,he⟩ := small_standard_transported_equation d hd
  obtain ⟨rr,hrr,hr⟩ := small_normalized_differentiable d hd
  refine ⟨min re rr,lt_min hre hrr,?_⟩
  intro s hs B v nu beta gamma patch hnu hb hgap hopen hord hB hv hsolve P c
    hdomain hsource hbackground hstart
  have hH : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  have hBd (p : Point) (hp : p∈halfSpace) : DifferentiableAt ℝ (correctionValue B) p :=
    (((hB p hp).differentiableWithinAt (by simp)).differentiableAt (hH.mem_nhds hp))
  have hvd (p : Point) (hp : p∈halfSpace) : DifferentiableAt ℝ (correctionValue v) p :=
    (((hv p hp).differentiableWithinAt (by simp)).differentiableAt (hH.mem_nhds hp))
  have hU := fun p hp hph => hr s (hs.trans_le (min_le_right _ _)) v p
    (hord p hp) (hvd p hph)
  have heq := fun p hp hph => he s (hs.trans_le (min_le_left _ _)) B v p hph
    (hord p hp) (hBd p hph) (hvd p hph) (hsolve hph)
  simpa only [weight_at_capIndex nu hnu] using
    linear_finite_iteration standardReference (normalizeCorrection d s v)
      (transportedDifference d s B) (transportedResidual d s B) nu beta gamma patch
      (capIndex nu) P c hnu hb hgap hopen hU heq hdomain hsource hbackground hstart
      (capIndex nu) le_rfl

end KWA3TransportedOrdinaryIteration
