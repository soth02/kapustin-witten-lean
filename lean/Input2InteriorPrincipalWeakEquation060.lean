import Input2InteriorZeroExtensionAction059
import Input2InteriorZeroExtensionL2060
import ActionDecomposition336
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff ComplexInnerProductSpace InnerProductSpace
namespace Input2InteriorPrincipalWeakEquation060
open KWSeamm280 KWSzaHtail258

theorem zero_extension_weak_principal (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hu : ∀ᵐ x ∂muX, x ∉ K →
      ((u : Carrier muX) : X3 → CValue) x = 0)
    (phi : X3 → CValue) (hphi : ContDiff ℝ ∞ phi)
    (hphic : HasCompactSupport phi) :
    let Omega : Set X3 := {x : X3 | 0 < x 2}
    let u0 : X3 → CValue := Omega.indicator
      ((u : Carrier muX) : X3 → CValue)
    let f0 : X3 → CValue := Omega.indicator
      ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue)
    let w0 : X3 → CValue := Omega.indicator
      (fun x => KWPairConsumer330.potential d x
        (((u : Carrier muX) : X3 → CValue) x))
    Integrable (fun x =>
      ⟪∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j phi x),
        u0 x⟫_ℂ) volume ∧
      Integrable (fun x => ⟪phi x, f0 x - w0 x⟫_ℂ) volume ∧
      (∫ x,
        ⟪∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j phi x),
          u0 x⟫_ℂ ∂volume) =
        ∫ x, ⟪phi x, f0 x - w0 x⟫_ℂ ∂volume := by
  intro Omega u0 f0 w0
  have hact := Input2InteriorZeroExtensionAction059.zero_extension_weak_action
    d hs u K hK hKpos hu phi hphi hphic
  have hphiLp : MemLp phi 2 (volume : Measure X3) :=
    hphi.continuous.memLp_of_hasCompactSupport hphic
  have hwLp : MemLp w0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extended_potential_memLp
      d hs (u : Carrier muX) K hK hKpos hu
  -- Both raw functions are represented in L2; transport the pairing a.e.
  have hIw : Integrable (fun x => ⟪phi x, w0 x⟫_ℂ) volume := by
    apply (L2.integrable_inner (𝕜 := ℂ)
      (hphiLp.toLp phi) (hwLp.toLp w0)).congr
    filter_upwards [hphiLp.coeFn_toLp, hwLp.coeFn_toLp] with x hx hy
    rw [hx, hy]
  -- This equality is pointwise, including the height-zero boundary face.
  have hsplit : ∀ x : X3,
      ⟪∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j phi x),
        u0 x⟫_ℂ =
      ⟪KWHx608.action603 d phi x, u0 x⟫_ℂ - ⟪phi x, w0 x⟫_ℂ := by
    intro x
    by_cases hx : x ∈ Omega
    · simp only [u0, w0, Set.indicator_of_mem hx]
      rw [KWPair336.action_decomposition, inner_add_left,
        KWPairConsumer330.potential_clause]
      abel
    · simp only [u0, w0, Set.indicator_of_not_mem hx, inner_zero_right, sub_zero]
  -- Integrability is established before subtracting Bochner integrals.
  have hIp : Integrable (fun x =>
      ⟪∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j phi x),
        u0 x⟫_ℂ) volume :=
    (hact.1.sub hIw).congr (Filter.Eventually.of_forall fun x => (hsplit x).symm)
  have hIr : Integrable (fun x => ⟪phi x, f0 x - w0 x⟫_ℂ) volume := by
    simpa only [inner_sub_right] using hact.2.1.sub hIw
  refine ⟨hIp, hIr, ?_⟩
  calc
    (∫ x, ⟪∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j phi x),
        u0 x⟫_ℂ ∂volume) =
        (∫ x, ⟪KWHx608.action603 d phi x, u0 x⟫_ℂ ∂volume) -
          ∫ x, ⟪phi x, w0 x⟫_ℂ ∂volume := by
      simp_rw [hsplit]
      exact integral_sub hact.1 hIw
    _ = (∫ x, ⟪phi x, f0 x⟫_ℂ ∂volume) -
          ∫ x, ⟪phi x, w0 x⟫_ℂ ∂volume := by rw [hact.2.2]
    _ = ∫ x, ⟪phi x, f0 x - w0 x⟫_ℂ ∂volume := by
      simp_rw [inner_sub_right]
      exact (integral_sub hact.2.1 hIw).symm

end Input2InteriorPrincipalWeakEquation060
