import Input2CompactCutoffImportChecks485
import Input2InteriorOutputLocality058
import CommRep360
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory
open scoped Topology ContDiff ComplexInnerProductSpace InnerProductSpace
namespace Input2InteriorZeroExtensionAction059
open KWSeamm280 KWSzaHtail258 KWHx608 KWHx612

/-! Locality of the actual action `action603`: equal germs give equal values.
These are the congruence forms of the accepted `KWHx608` zero-locality templates
`coord_zero_local`, `spatial_zero_local`, `transverse_zero_local`, `action_zero_off_support`. -/

theorem coord_local (f g : KWStaticKWDerivatives.Point → ℝ)
    (p : KWStaticKWDerivatives.Point) (a : Fin 4)
    (h : f =ᶠ[𝓝 p] g) :
    KWStaticKWDerivatives.coordDeriv f p a = KWStaticKWDerivatives.coordDeriv g p a := by
  have hc : Continuous (fun s : ℝ => Function.update p a s) := by fun_prop
  have ht : Filter.Tendsto (fun s : ℝ => Function.update p a s) (𝓝 (p a)) (𝓝 p) := by
    simpa only [Function.update_eq_self] using hc.tendsto (p a)
  have he : (fun s : ℝ => f (Function.update p a s)) =ᶠ[𝓝 (p a)]
      (fun s : ℝ => g (Function.update p a s)) := ht.eventually h
  change deriv (fun s => f (Function.update p a s)) (p a) =
    deriv (fun s => g (Function.update p a s)) (p a)
  rw [he.deriv_eq]

theorem spatial_local (u w : KWTargetPerturbation.Field)
    (p : KWTargetPerturbation.Point) (h : u =ᶠ[𝓝 p] w) :
    KWA3StaticTimeSplit.spatialDerivatives u p =
      KWA3StaticTimeSplit.spatialDerivatives w p := by
  funext a i k
  dsimp [KWA3StaticTimeSplit.spatialDerivatives, KWStaticKWReconstruction.derivatives]
  split_ifs
  · rfl
  · apply coord_local
    filter_upwards [h] with q hq
    simp [hq]

theorem transverse_local (d : KWTargetApproximation.Data)
    (u w : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point)
    (h1 : u.1 =ᶠ[𝓝 p] w.1) (h2 : u.2 =ᶠ[𝓝 p] w.2) :
    KWA3StaticTimeSplit.transverseAt d u p = KWA3StaticTimeSplit.transverseAt d w p := by
  simp only [KWA3StaticTimeSplit.transverseAt]
  rw [spatial_local _ _ _ h1, spatial_local _ _ _ h2, h1.eq_of_nhds, h2.eq_of_nhds]

theorem action_local (d : KWTargetApproximation.Data)
    (v w : X3 → CValue) (x : X3) (h : v =ᶠ[𝓝 x] w) :
    action603 d v x = action603 d w x := by
  let p := eT.symm (0,x)
  have hp : (fun j : Fin 3 => p j.succ) = x := by rfl
  have hc : Continuous (fun q : KWTargetPerturbation.Point => fun j : Fin 3 => q j.succ) :=
    continuous_pi fun j => continuous_apply j.succ
  have ht : Filter.Tendsto (fun q : KWTargetPerturbation.Point => fun j : Fin 3 => q j.succ)
      (𝓝 p) (𝓝 x) := by simpa only [hp] using hc.continuousAt (x := p)
  have he := ht.eventually h
  have hr : (liftReal603 v).1 =ᶠ[𝓝 p] (liftReal603 w).1 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftReal603, hq]
  have hr2 : (liftReal603 v).2 =ᶠ[𝓝 p] (liftReal603 w).2 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftReal603, hq]
  have hi : (liftImag603 v).1 =ᶠ[𝓝 p] (liftImag603 w).1 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftImag603, hq]
  have hi2 : (liftImag603 v).2 =ᶠ[𝓝 p] (liftImag603 w).2 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftImag603, hq]
  apply PiLp.ext
  intro rk
  change (_ : ℂ) + Complex.I * (_ : ℂ) = (_ : ℂ) + Complex.I * (_ : ℂ)
  rw [transverse_local d _ _ p hr hr2, transverse_local d _ _ p hi hi2]

/-- Pairing against a zero extension is the zero extension of the pairing. -/
theorem inner_indicator_right (Omega : Set X3) (a b : X3 → CValue) :
    (fun x => ⟪a x, Omega.indicator b x⟫_ℂ) =
      Omega.indicator (fun x => ⟪a x, b x⟫_ℂ) := by
  funext x
  by_cases hx : x ∈ Omega <;> simp [Set.indicator, hx]

theorem zero_extension_weak_action (d : KWTargetApproximation.Data)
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
    Integrable (fun x => ⟪action603 d phi x, u0 x⟫_ℂ) volume ∧
      Integrable (fun x => ⟪phi x, f0 x⟫_ℂ) volume ∧
      (∫ x, ⟪action603 d phi x, u0 x⟫_ℂ ∂volume) =
        ∫ x, ⟪phi x, f0 x⟫_ℂ ∂volume := by
  intro Omega u0 f0
  let f : Carrier muX := LinearPMap.adjoint (KWHx644.T_d d hs) u
  -- Step 1: output support, from the accepted 481 child.
  have hf : ∀ᵐ x ∂muX, x ∉ K → (f : X3 → CValue) x = 0 :=
    Input2InteriorOutputLocality058.adjoint_output_zero_off_compact d hs u K hK hKpos hu
  -- Step 2: the accepted 485 cutoff and the actual test `v = eta • phi`.
  obtain ⟨eta, heta, hetac, hetas, hone⟩ :=
    Input2CompactCutoffImportChecks485.importing_application K hK hKpos
  let v : X3 → CValue := fun x => eta x • phi x
  have ht : Test603 v := by
    refine ⟨heta.smul hphi, hetac.smul_right, ?_⟩
    exact (tsupport_smul_subset_left eta phi).trans hetas
  let vt : testSpace := ⟨v, ht⟩
  -- Step 3: on K, `v` and `phi` have equal germs.
  have hgerm : ∀ x ∈ K, v =ᶠ[𝓝 x] phi := by
    intro x hx
    filter_upwards [hone x hx] with y hy
    simp [v, hy]
  -- Step 4: the scalar pairings agree muX-a.e.
  have hE1 : (fun x => ⟪action603 d v x, (u : Carrier muX) x⟫_ℂ) =ᵐ[muX]
      (fun x => ⟪action603 d phi x, (u : Carrier muX) x⟫_ℂ) := by
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [action_local d v phi x (hgerm x hxK)]
    · rw [hx hxK]
      simp
  have hE2 : (fun x => ⟪v x, (f : X3 → CValue) x⟫_ℂ) =ᵐ[muX]
      (fun x => ⟪phi x, (f : X3 → CValue) x⟫_ℂ) := by
    filter_upwards [hf] with x hx
    by_cases hxK : x ∈ K
    · rw [(hgerm x hxK).eq_of_nhds]
    · rw [hx hxK]
      simp
  -- Step 5: integrability on muX.
  have hI1v : Integrable (fun x => ⟪action603 d v x, (u : Carrier muX) x⟫_ℂ) muX := by
    apply (L2.integrable_inner (𝕜 := ℂ)
      (KWHx644.T_d d hs (KWHx644.testEquiv vt)) (u : Carrier muX)).congr
    filter_upwards [KWHx644.T_d_rep d hs vt] with x hx
    rw [hx]
  have hI2v : Integrable (fun x => ⟪v x, (f : X3 → CValue) x⟫_ℂ) muX :=
    (KWCommRep360.compact_pair_integrable v ht.1.continuous ht.2.1 f).1
  have hI1 := hI1v.congr hE1
  have hI2 := hI2v.congr hE2
  -- Step 6: the restricted weak identity, conjugate-first.
  have hadj := (LinearPMap.adjoint_isFormalAdjoint
    (KWHx644.T_d_dense d hs)).symm (KWHx644.testEquiv vt) u
  have hEq : (∫ x, ⟪action603 d phi x, (u : Carrier muX) x⟫_ℂ ∂muX) =
      ∫ x, ⟪phi x, (f : X3 → CValue) x⟫_ℂ ∂muX := by
    rw [← integral_congr_ae hE1, ← integral_congr_ae hE2,
      ← KWCommRep360.action_inner_rep d hs vt (u : Carrier muX),
      ← KWCommRep360.test_inner_rep vt f]
    exact hadj
  -- Step 7: zero extension to full volume.
  have hOmega : MeasurableSet Omega :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have hmu : muX = volume.restrict Omega := rfl
  have hL : (fun x => ⟪action603 d phi x, u0 x⟫_ℂ) =
      Omega.indicator (fun x => ⟪action603 d phi x, (u : Carrier muX) x⟫_ℂ) :=
    inner_indicator_right Omega _ _
  have hR : (fun x => ⟪phi x, f0 x⟫_ℂ) =
      Omega.indicator (fun x => ⟪phi x, (f : X3 → CValue) x⟫_ℂ) :=
    inner_indicator_right Omega _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, integrable_indicator_iff hOmega]
    show Integrable _ (volume.restrict Omega)
    rw [← hmu]
    exact hI1
  · rw [hR, integrable_indicator_iff hOmega]
    show Integrable _ (volume.restrict Omega)
    rw [← hmu]
    exact hI2
  · rw [hL, hR, integral_indicator hOmega, integral_indicator hOmega, ← hmu]
    exact hEq

end Input2InteriorZeroExtensionAction059
