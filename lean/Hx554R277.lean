import Join345R277
set_option autoImplicit false
noncomputable section
namespace KWHx554
open MeasureTheory KWSzaHtail258 KWJPrime345
open scoped ComplexInnerProductSpace

noncomputable def fourier (hC : KWSzaD7251.PlanVV ℂ) (f : KWA3OutputL2.OutputL2) :
    ℝ → Carrier KWSeamm280.muX :=
  @KWJoin291.fhatL _ _ KWSeamm280.muX KWS6290.separableSpace_carrier_muX hC Jp f

-- 197 STATEMENT.md:5 and PROOF.md S10, with T denoting H0 restricted to C3.
-- This is a new premise, NOT a theorem supplying the Fourier/time-derivative argument.
noncomputable def Fourier197 (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarData d) (hC : KWSzaD7251.PlanVV ℂ)
    (T : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX) : Prop :=
  ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
    ∀ᵐ xi : ℝ, ∀ v : T.domain,
      @Inner.inner ℂ (Carrier KWSeamm280.muX) _ (fourier hC f xi) (T v + (Complex.I * (xi : ℂ)) • (v : Carrier KWSeamm280.muX)) = 0

noncomputable def nullSet (hC : KWSzaD7251.PlanVV ℂ)
    (T : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX)
    (f : KWA3OutputL2.OutputL2) : Set ℝ :=
  {xi | ¬ ∀ v : T.domain,
    @Inner.inner ℂ (Carrier KWSeamm280.muX) _ (fourier hC f xi) (T v + (Complex.I * (xi : ℂ)) • (v : Carrier KWSeamm280.muX)) = 0}

theorem eigen_of_pairing
    {T : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX}
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX)))
    (y : Carrier KWSeamm280.muX) (xi : ℝ)
    (hp : ∀ v : T.domain, @Inner.inner ℂ (Carrier KWSeamm280.muX) _ y (T v + (Complex.I * (xi : ℂ)) • (v : Carrier KWSeamm280.muX)) = 0) :
    ∃ x : (LinearPMap.adjoint T).domain, (x : Carrier KWSeamm280.muX) = y ∧
      LinearPMap.adjoint T x = (Complex.I * (xi : ℂ)) • (x : Carrier KWSeamm280.muX) := by
  have he : ∀ v : T.domain,
      @Inner.inner ℂ (Carrier KWSeamm280.muX) _ ((Complex.I * (xi : ℂ)) • y) (v : Carrier KWSeamm280.muX) = @Inner.inner ℂ (Carrier KWSeamm280.muX) _ y (T v) := by
    intro v
    have hv := hp v
    rw [inner_add_right, inner_smul_right] at hv
    rw [inner_smul_left]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    linear_combination -hv
  have hm := LinearPMap.mem_adjoint_domain_of_exists y ⟨(Complex.I * (xi : ℂ)) • y, he⟩
  exact ⟨⟨y, hm⟩, rfl, LinearPMap.adjoint_apply_eq hT ⟨y, hm⟩ he⟩

theorem hN_Jp (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    (T : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX)
    (h197 : Fourier197 d hs hC T) :
    ∀ f, KWSzaD7251.StaticOrth d hs.1 f → volume (nullSet hC T f) = 0 := by
  intro f hf
  exact ae_iff.mp (h197 f hf)

theorem hx_Jp (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    {T : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX}
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX)))
    (h197 : Fourier197 d hs hC T) :
    ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ xi : ℝ, xi ∉ nullSet hC T f →
      ∃ x : (LinearPMap.adjoint T).domain, (x : Carrier KWSeamm280.muX) = fourier hC f xi ∧
      LinearPMap.adjoint T x = (Complex.I * (xi : ℂ)) • (x : Carrier KWSeamm280.muX) := by
  classical
  intro f _ xi hxi
  exact eigen_of_pairing hT _ xi (by simpa only [nullSet, Set.mem_setOf_eq, not_not] using hxi)

theorem sza_of_Fourier197 (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (h197 : Fourier197 d hs hC T) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWJPrimeSep345.sza_of_join_Jp_sep d hs hC hTH hT hSA hdom
    (nullSet hC T) (hN_Jp d hs hC T h197) (hx_Jp d hs hC hT h197)

theorem staticOrth_zero (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d) :
    KWSzaD7251.StaticOrth d hs.1 0 := by
  intro u hu
  simp
end KWHx554
