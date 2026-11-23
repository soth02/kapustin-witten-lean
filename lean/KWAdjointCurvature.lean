import Input2WeakSolutionZero024

open MeasureTheory
open scoped LinearPMap ContDiff InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KWAdjointCurvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real curvature condition on graph pairs x, y=Ax in dom(A). -/
def Acceleration (A : E →ₗ.[ℂ] E) : Prop :=
  ∀ x y : A.domain, A x = (y : E) → 0 ≤ ‖(y:E)‖^2 + (RCLike.re ⟪(x:E), A y⟫_ℂ)

theorem of_symmetric {A : E →ₗ.[ℂ] E} (h : A.IsFormalAdjoint A) : Acceleration A := by
  intro x y hxy
  rw [← h x y,hxy,inner_self_eq_norm_sq]
  positivity

theorem energy_convex {A : E →ₗ.[ℂ] E} (h : Acceleration A) {Γ Γ1 Γ2 : ℝ → E}
    (h1 : ∀ s, HasDerivAt Γ (Γ1 s) s) (h2 : ∀ s, HasDerivAt Γ1 (Γ2 s) s)
    (graph : ∀ s, ∃ x y : A.domain, (x:E)=Γ s ∧ (y:E)=Γ1 s ∧ A x=Γ1 s ∧ A y=Γ2 s)
    (s : ℝ) :
    HasDerivAt (fun r => ‖Γ r‖^2) (2*(RCLike.re ⟪Γ s,Γ1 s⟫_ℂ)) s ∧
    HasDerivAt (fun r => 2*(RCLike.re ⟪Γ r,Γ1 r⟫_ℂ)) (2*(‖Γ1 s‖^2+(RCLike.re ⟪Γ s,Γ2 s⟫_ℂ))) s ∧
    0 ≤ 2*(‖Γ1 s‖^2+(RCLike.re ⟪Γ s,Γ2 s⟫_ℂ)) := by
  have hself := (RCLike.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s ((h1 s).inner ℂ (h1 s))
  have hcross := (RCLike.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s ((h1 s).inner ℂ (h2 s))
  obtain ⟨x,y,hx,hy,ex,ey⟩ := graph s
  refine ⟨?_,(hcross.const_mul 2).congr_deriv ?_,?_⟩
  · convert hself using 1
    · funext r
      exact (inner_self_eq_norm_sq (𝕜:=ℂ) (Γ r)).symm
    · change 2 * (RCLike.re ⟪Γ s,Γ1 s⟫_ℂ) = RCLike.re (⟪Γ s,Γ1 s⟫_ℂ + ⟪Γ1 s,Γ s⟫_ℂ)
      rw [map_add,inner_re_symm (𝕜:=ℂ) (Γ1 s) (Γ s)]
      ring
  · change 2 * (RCLike.re (⟪Γ s,Γ2 s⟫_ℂ + ⟪Γ1 s,Γ1 s⟫_ℂ)) = _
    rw [map_add, inner_self_eq_norm_sq]
    ring
  · have z := h x y (ex.trans hy.symm)
    rw [hx,hy,ey] at z
    linarith

variable [CompleteSpace E]

theorem weak_zero {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (hcurve : Acceleration T†)
    {G : ℝ → E} (hGm : AEStronglyMeasurable G volume)
    (hG2 : Integrable (fun t => ‖G t‖^2))
    (hweak : ∀ v : T.domain, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ t, ⟪G t, (((deriv φ t : ℝ) : ℂ) • (v:E) + (φ t : ℂ) • T v)⟫_ℂ = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), G t = 0 := by
  have hloc : LocallyIntegrable G :=
    (WZMollifyL2.mollify_sq_integrable
      (κ := fun _ : ℝ => (0 : ℝ)) continuous_const HasCompactSupport.zero hGm hG2).1
  apply ae_eq_zero_of_mollify_eq_zero hloc
  intro κ hκ hκc
  have hκ1 : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.mp hκ).2
  have hκ1c : HasCompactSupport (deriv κ) := hκc.deriv
  let Γ : ℝ → E := fun s => ∫ t, κ (s - t) • G t
  let Γ1 : ℝ → E := fun s => ∫ t, deriv κ (s - t) • G t
  let Γ2 : ℝ → E := fun s => ∫ t, deriv (deriv κ) (s - t) • G t
  have h1 : ∀ s, HasDerivAt Γ (Γ1 s) s :=
    fun s => WZMollifyDeriv357.hasDerivAt_mollify hκ hκc hloc s
  have h2 : ∀ s, HasDerivAt Γ1 (Γ2 s) s :=
    fun s => WZMollifyDeriv357.hasDerivAt_mollify hκ1 hκ1c hloc s
  have hgraph : ∀ s, ∃ x y : T†.domain,
      (x : E) = Γ s ∧ (y : E) = Γ1 s ∧ T† x = Γ1 s ∧ T† y = Γ2 s := by
    intro s
    obtain ⟨x, hx, hAx⟩ := WeakAdj363.mollify_mem_adjoint hT hloc hweak hκ hκc s
    obtain ⟨y, hy, hAy⟩ := WeakAdj363.mollify_mem_adjoint hT hloc hweak hκ1 hκ1c s
    exact ⟨x, y, hx, hy, hAx, hAy⟩
  have hen := energy_convex hcurve h1 h2 hgraph
  have hm : Monotone (fun s => 2 * RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ1 s))) :=
    monotone_of_hasDerivAt_nonneg (fun s => (hen s).2.1) (fun s => (hen s).2.2)
  have hz : ∀ s, ‖Γ s‖ ^ 2 = 0 :=
    WZConvex354.eq_zero_of_monotone_deriv (fun s => (hen s).1) hm
      (fun s => sq_nonneg _) (WZMollifyL2.mollify_sq_integrable hκ.continuous hκc hGm hG2).2
  intro s
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz s))


end KWAdjointCurvature
