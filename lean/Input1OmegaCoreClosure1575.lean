import Input1IntegralWeak1540
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# 1575: the original Core is closed under the literal Omega; weak square on Core tests

Port of accepted Written1532 PROOF section 5 and the two-line square of Written1534 (5.1) /
Written1543 section 4, on the UNCHANGED objects `Sphere, V, upper, area, Core, IsCore,
SmoothSection, nablaS, higgsAction, angularOriginal, UinvCore, Omega` and
`Input1IntegralWeak1540.WeakOmega`.

Route.  `Omega xi = angularOriginal (UinvCore xi)`.  With `F q = frame (-1) q (ambientExtension xi q)`
(the ambient map used by `frameCore`), `nablaS_with_any_extension` identifies every tangential
derivative term with `fderiv F q (tangentA q (sigma i))` at sphere points, a globally smooth
ambient expression.  The only singular coefficient is `tau⁻¹` in `higgsAction`; it is replaced by
the smooth cut-off inverse `cutInv δ (q 2)`, which equals `(q 2)⁻¹` for `q 2 ≥ δ`, where `δ > 0`
is a lower bound of `tau` on the compact `tsupport xi.val ⊆ upper`.  Off that support `xi`, hence
`UinvCore xi`, vanishes, so both coefficients act on `0`.  This gives an explicit global
`ContDiff ℝ ∞` ambient map whose sphere trace is `Omega xi` everywhere.  The support inclusion
uses a tangential locality lemma proved along `sphereCurve`.
-/

set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 MeasureTheory Filter Set
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology

namespace Input1OmegaCoreClosure1575

/-! ## Algebraic and coordinate helpers -/

theorem diagonalAd_zero (a : Space) : diagonalAd a 0 = 0 := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket]

theorem coord_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => q i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff

theorem diagonalAd_contDiff {a : Space → Space} {v : Space → V}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun q => diagonalAd (a q) (v q)) := by
  rw [contDiff_euclidean]
  intro k
  have hac (i : Fin 3) : ContDiff ℝ ∞ (fun q => a q i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp ha
  have hvc (i : Fin 3) : ContDiff ℝ ∞ (fun q => v q (k.1, i)) :=
    (EuclideanSpace.proj (k.1, i) : V →L[ℝ] ℝ).contDiff.comp hv
  rcases k with ⟨k, i⟩
  fin_cases i <;> dsimp [diagonalAd, taubesBracket]
  · exact contDiff_const.mul (((hac 1).mul (hvc 2)).sub ((hac 2).mul (hvc 1)))
  · exact contDiff_const.mul (((hac 2).mul (hvc 0)).sub ((hac 0).mul (hvc 2)))
  · exact contDiff_const.mul (((hac 0).mul (hvc 1)).sub ((hac 1).mul (hvc 0)))

/-! ## Ambient copies of the sphere coefficients (p.val replaced by q) -/

/-- Ambient copy of `tangentProjection`. -/
noncomputable def tangentA (q v : Space) : Space := v - ⟪q, v⟫_ℝ • q
/-- Ambient copy of `Q2` (`1 + tau^2/3`). -/
noncomputable def Q2A (q : Space) : ℝ := 1 + (q 2) ^ 2 / 3
/-- Ambient copy of `connection`. -/
noncomputable def connectionA (q v : Space) : Space :=
  ((q 0 * v 1 - q 1 * v 0) / Q2A q) • sigma 2
/-- Ambient copy of `scaledHiggs`. -/
noncomputable def scaledHiggsA (q : Space) (i : Fin 3) : Space :=
  ![-((q 0^2-q 1^2) / (2*Q2A q)) • sigma 0
      - ((2*q 0*q 1) / (2*Q2A q)) • sigma 1,
    ((2*q 0*q 1) / (2*Q2A q)) • sigma 0
      - ((q 0^2-q 1^2) / (2*Q2A q)) • sigma 1,
    -((q 0^2+q 1^2+4*q 2^2) / (2*Q2A q)) • sigma 2] i
/-- Smooth cut-off inverse: zero for `t ≤ δ/4`, equal to `t⁻¹` for `t ≥ δ/2`. -/
noncomputable def cutInv (δ t : ℝ) : ℝ := Real.smoothTransition (4 * t / δ - 1) * t⁻¹
/-- The explicit ambient extension of `UinvCore xi` (the one inside `frameCore (-1)`). -/
noncomputable def frameExt (xi : Core) (q : Space) : V := frame (-1) q (ambientExtension xi q)
/-- Ambient covariant tangential derivative of `UinvCore xi`. -/
noncomputable def nablaA (xi : Core) (q : Space) (i : Fin 3) : V :=
  fderiv ℝ (frameExt xi) q (tangentA q (sigma i)) +
    diagonalAd (connectionA q (tangentA q (sigma i))) (frameExt xi q)
/-- Ambient Higgs term with `tau⁻¹` replaced by the cut-off inverse. -/
noncomputable def higgsA (δ : ℝ) (xi : Core) (q : Space) (i : Fin 3) : V :=
  diagonalAd (scaledHiggsA q i) (cutInv δ (q 2) • frameExt xi q)
/-- The explicit ambient map whose sphere trace is `Omega xi`. -/
noncomputable def omegaA (δ : ℝ) (xi : Core) (q : Space) : V :=
  nablaA xi q 2 + gamma1 (nablaA xi q 0) + gamma2 (nablaA xi q 1) +
    rho1 (higgsA δ xi q 0) + rho2 (higgsA δ xi q 1) + rho3 (higgsA δ xi q 2)

/-! ## Smoothness of the ambient pieces -/

theorem Q2A_pos (q : Space) : 0 < Q2A q := by unfold Q2A; positivity

theorem Q2A_contDiff : ContDiff ℝ ∞ Q2A :=
  contDiff_const.add (((coord_contDiff 2).pow 2).div_const 3)

theorem tangentA_contDiff (v : Space) : ContDiff ℝ ∞ (fun q : Space => tangentA q v) :=
  contDiff_const.sub ((ContDiff.inner ℝ contDiff_id contDiff_const).smul contDiff_id)

theorem connectionA_contDiff {v : Space → Space} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun q => connectionA q (v q)) := by
  have h0 := coord_contDiff 0
  have h1 := coord_contDiff 1
  have hv0 : ContDiff ℝ ∞ (fun q => v q 0) :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff.comp hv
  have hv1 : ContDiff ℝ ∞ (fun q => v q 1) :=
    (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).contDiff.comp hv
  exact (((h0.mul hv1).sub (h1.mul hv0)).div Q2A_contDiff (fun q => (Q2A_pos q).ne')).smul
    contDiff_const

theorem scaledHiggsA_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun q => scaledHiggsA q i) := by
  have hQ := Q2A_contDiff
  have hd : ∀ q : Space, 2 * Q2A q ≠ 0 := fun q => mul_ne_zero (by norm_num) (Q2A_pos q).ne'
  have h0 := coord_contDiff 0
  have h1 := coord_contDiff 1
  have h2 := coord_contDiff 2
  fin_cases i <;> dsimp [scaledHiggsA]
  · exact (((h0.pow 2).sub (h1.pow 2)).div (contDiff_const.mul hQ) hd).neg.smul
      contDiff_const |>.sub
      (((contDiff_const.mul h0).mul h1).div (contDiff_const.mul hQ) hd |>.smul contDiff_const)
  · exact ((((contDiff_const.mul h0).mul h1).div (contDiff_const.mul hQ) hd).smul
      contDiff_const).sub
      ((((h0.pow 2).sub (h1.pow 2)).div (contDiff_const.mul hQ) hd).smul contDiff_const)
  · exact (((((h0.pow 2).add (h1.pow 2)).add (contDiff_const.mul (h2.pow 2))).div
      (contDiff_const.mul hQ) hd).neg.smul contDiff_const)

theorem cutInv_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (cutInv δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t / δ - 1)) :=
      (Real.smoothTransition.contDiff (n := ⊤)).comp
        (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
    exact hs.contDiffAt.mul (contDiffAt_inv ℝ ht.ne')
  · have hlt : t < δ / 4 := by linarith [le_of_not_lt ht]
    have hev : cutInv δ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hs' : s < δ / 4 := hs
      have h4 : 4 * s / δ ≤ 1 := by rw [div_le_one hδ]; linarith
      unfold cutInv
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem cutInv_eq {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : cutInv δ t = t⁻¹ := by
  have h2 : 2 ≤ 4 * t / δ := by rw [le_div_iff₀ hδ]; linarith
  unfold cutInv
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem frameExt_contDiff (xi : Core) : ContDiff ℝ ∞ (frameExt xi) :=
  frame_smooth (-1) (ambientExtension_smooth xi)

theorem frameExt_trace (xi : Core) (p : Sphere) :
    frameExt xi p.val = (UinvCore xi).val p := by
  show frame (-1) p.val (ambientExtension xi p.val) = _
  rw [ambientExtension_restrict]
  rfl

theorem nablaA_contDiff (xi : Core) (i : Fin 3) : ContDiff ℝ ∞ (fun q => nablaA xi q i) := by
  have hF := frameExt_contDiff xi
  have hdF : ContDiff ℝ ∞ (fderiv ℝ (frameExt xi)) := (contDiff_infty_iff_fderiv.mp hF).2
  exact (hdF.clm_apply (tangentA_contDiff (sigma i))).add
    (diagonalAd_contDiff (connectionA_contDiff (tangentA_contDiff (sigma i))) hF)

theorem higgsA_contDiff {δ : ℝ} (hδ : 0 < δ) (xi : Core) (i : Fin 3) :
    ContDiff ℝ ∞ (fun q => higgsA δ xi q i) :=
  diagonalAd_contDiff (scaledHiggsA_contDiff i)
    (((cutInv_contDiff hδ).comp (coord_contDiff 2)).smul (frameExt_contDiff xi))

theorem omegaA_contDiff {δ : ℝ} (hδ : 0 < δ) (xi : Core) : ContDiff ℝ ∞ (omegaA δ xi) :=
  (((((nablaA_contDiff xi 2).add (gamma1.contDiff.comp (nablaA_contDiff xi 0))).add
    (gamma2.contDiff.comp (nablaA_contDiff xi 1))).add
    (rho1.contDiff.comp (higgsA_contDiff hδ xi 0))).add
    (rho2.contDiff.comp (higgsA_contDiff hδ xi 1))).add
    (rho3.contDiff.comp (higgsA_contDiff hδ xi 2))

/-! ## Traces on the sphere -/

/-- A positive lower bound of `tau` on the compact support (vacuous when it is empty). -/
theorem exists_tau_lower (xi : Core) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport xi.val, δ ≤ tau p := by
  rcases (tsupport xi.val).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · have hK : IsCompact (tsupport xi.val) := (isClosed_tsupport _).isCompact
    obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn h continuous_tau.continuousOn
    exact ⟨tau p0, xi.property.2.2 hp0, fun p hp => isMinOn_iff.mp hmin p hp⟩

theorem nabla_trace (xi : Core) (p : Sphere) (i : Fin 3) :
    nablaA xi p.val i = nablaS (UinvCore xi) p i := by
  rw [nablaS_with_any_extension (UinvCore xi) (frameExt_contDiff xi) (frameExt_trace xi) p i]
  unfold nablaA
  rw [frameExt_trace]
  rfl

theorem higgs_trace {δ : ℝ} (hδ : 0 < δ) (xi : Core)
    (hK : ∀ p ∈ tsupport xi.val, δ ≤ tau p) (p : Sphere) (i : Fin 3) :
    higgsA δ xi p.val i = higgsAction (UinvCore xi) p i := by
  have hc : cutInv δ (p.val 2) • (UinvCore xi).val p = (tau p)⁻¹ • (UinvCore xi).val p := by
    by_cases hx : xi.val p = 0
    · have h0 : (UinvCore xi).val p = 0 := by
        show frame (-1) p.val (xi.val p) = 0
        rw [hx, frame_zero]
      rw [h0, smul_zero, smul_zero]
    · have hp : p ∈ tsupport xi.val := subset_tsupport _ hx
      show cutInv δ (tau p) • _ = _
      rw [cutInv_eq hδ (hK p hp)]
  show diagonalAd (scaledHiggsA p.val i) (cutInv δ (p.val 2) • frameExt xi p.val) =
    diagonalAd (scaledHiggs p i) ((tau p)⁻¹ • (UinvCore xi).val p)
  rw [frameExt_trace, hc]
  rfl

theorem omegaA_trace {δ : ℝ} (hδ : 0 < δ) (xi : Core)
    (hK : ∀ p ∈ tsupport xi.val, δ ≤ tau p) (p : Sphere) :
    omegaA δ xi p.val = Omega xi p := by
  show nablaA xi p.val 2 + gamma1 (nablaA xi p.val 0) + gamma2 (nablaA xi p.val 1) +
    rho1 (higgsA δ xi p.val 0) + rho2 (higgsA δ xi p.val 1) + rho3 (higgsA δ xi p.val 2) =
    angularOriginal (UinvCore xi) p
  rw [nabla_trace, nabla_trace, nabla_trace, higgs_trace hδ xi hK, higgs_trace hδ xi hK,
    higgs_trace hδ xi hK]
  rfl

/-- `Omega xi` is a smooth section, witnessed by the explicit global map `omegaA δ xi`. -/
theorem omega_smooth (xi : Core) : SmoothSection (Omega xi) := by
  obtain ⟨δ, hδ, hK⟩ := exists_tau_lower xi
  exact ⟨omegaA δ xi, omegaA_contDiff hδ xi, omegaA_trace hδ xi hK⟩

/-! ## Locality of tangential derivatives and the support inclusion -/

/-- If a smooth ambient map vanishes at the sphere points near `p`, its tangential derivative
at `p` vanishes (proved along `sphereCurve`, no choice of extension). -/
theorem tangent_derivative_local {F : Space → V} (hF : ContDiff ℝ ∞ F) (p : Sphere)
    (hzero : ∀ᶠ q : Sphere in 𝓝 p, F q.val = 0) (v : Space) :
    fderiv ℝ F p.val (tangentProjection p v) = 0 := by
  let w := tangentProjection p v
  have hw : ⟪p.val, w⟫_ℝ = 0 := tangentProjection_orthogonal p v
  have hg := sphereCurve_deriv p w hw
  have hdF := ((hF.differentiable (by simp) (sphereCurve p.val w 0)).hasFDerivAt
    ).comp_hasDerivAt 0 hg
  rw [sphereCurve_zero] at hdF
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype _ _ _).mp hzero
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hp0 : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hne : ∀ᶠ h in 𝓝 (0 : ℝ), p.val + h • w ≠ 0 := by
    apply (line_deriv p.val w).continuousAt.eventually_ne
    simpa using hp0
  have hcu : ∀ᶠ h in 𝓝 (0 : ℝ), sphereCurve p.val w h ∈ u := by
    have hu' : u ∈ 𝓝 (sphereCurve p.val w 0) := by rw [sphereCurve_zero]; exact hu
    exact hg.continuousAt.preimage_mem_nhds hu'
  have hev : (fun h => F (sphereCurve p.val w h)) =ᶠ[𝓝 0] (fun _ => (0 : V)) := by
    filter_upwards [hne, hcu] with h hh hhu
    have hm : sphereCurve p.val w h ∈ Metric.sphere (0 : Space) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hh)
    exact @hsub ⟨_, hm⟩ hhu
  exact hdF.unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq hev)

theorem omega_zero_off (xi : Core) (p : Sphere) (hp : p ∉ tsupport xi.val) :
    Omega xi p = 0 := by
  have hev : xi.val =ᶠ[𝓝 p] 0 := not_mem_tsupport_iff_eventuallyEq.mp hp
  have hFz : ∀ᶠ q : Sphere in 𝓝 p, frameExt xi q.val = 0 := by
    filter_upwards [hev] with q hq
    rw [frameExt_trace]
    show frame (-1) q.val (xi.val q) = 0
    simp only [hq, Pi.zero_apply, frame_zero]
  have hxp : xi.val p = 0 := by simpa using hev.eq_of_nhds
  have hη : (UinvCore xi).val p = 0 := by
    show frame (-1) p.val (xi.val p) = 0
    rw [hxp, frame_zero]
  have hn (i : Fin 3) : nablaS (UinvCore xi) p i = 0 := by
    rw [nablaS_with_any_extension (UinvCore xi) (frameExt_contDiff xi) (frameExt_trace xi) p i,
      tangent_derivative_local (frameExt_contDiff xi) p hFz, hη, diagonalAd_zero, add_zero]
  have hh (i : Fin 3) : higgsAction (UinvCore xi) p i = 0 := by
    show diagonalAd (scaledHiggs p i) ((tau p)⁻¹ • (UinvCore xi).val p) = 0
    rw [hη, smul_zero, diagonalAd_zero]
  show nablaS (UinvCore xi) p 2 + gamma1 (nablaS (UinvCore xi) p 0) +
    gamma2 (nablaS (UinvCore xi) p 1) + rho1 (higgsAction (UinvCore xi) p 0) +
    rho2 (higgsAction (UinvCore xi) p 1) + rho3 (higgsAction (UinvCore xi) p 2) = 0
  simp only [hn, hh, map_zero, add_zero]

/-! ## The four exported declarations -/

/-- (2) Omega does not enlarge the support. -/
theorem omega_tsupport_subset (xi : Core) : tsupport (Omega xi) ⊆ tsupport xi.val :=
  closure_minimal (fun p hp => by
    by_contra hq
    exact hp (omega_zero_off xi p hq)) (isClosed_tsupport xi.val)

/-- (1) Omega sends Core to Core. -/
theorem omega_isCore (xi : Core) : IsCore (Omega xi) :=
  ⟨omega_smooth xi, HasCompactSupport.of_compactSpace _,
    (omega_tsupport_subset xi).trans xi.property.2.2⟩

/-- (3) The Core section `Omega xi` (no choice in this data definition). -/
noncomputable def omegaCore (xi : Core) : Core := ⟨Omega xi, omega_isCore xi⟩

theorem omegaCore_val (xi : Core) : (omegaCore xi).val = Omega xi := rfl

/-- Two applications of the weak identity, for any Core `eta` whose values are `Omega phi`. -/
theorem weak_square_of (f0 : Sphere → V) (lambda : ℝ)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda) (phi eta : Core)
    (h : eta.val = Omega phi) :
    (∫ p : Sphere, ⟪f0 p, Omega eta p⟫_ℝ ∂area) =
      lambda ^ 2 * ∫ p : Sphere, ⟪f0 p, phi.val p⟫_ℝ ∂area := by
  rw [hweak eta, h, hweak phi]
  ring

/-- (4) The weak eigen identity squares on Core tests. -/
theorem weak_square_testing (f0 : Sphere → V) (lambda : ℝ)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda) (phi : Core) :
    (∫ p : Sphere, ⟪f0 p, Omega (omegaCore phi) p⟫_ℝ ∂area) =
      lambda ^ 2 * ∫ p : Sphere, ⟪f0 p, phi.val p⟫_ℝ ∂area :=
  weak_square_of f0 lambda hweak phi (omegaCore phi) (omegaCore_val phi)

/-! ## Non-vacuity witnesses -/

theorem weakOmega_zero (lambda : ℝ) : Input1IntegralWeak1540.WeakOmega (fun _ => 0) lambda := by
  intro eta
  simp

theorem omegaCore_witness_val : (omegaCore coreWitness).val = Omega coreWitness := rfl

theorem weak_square_witness :
    (∫ p : Sphere, ⟪(fun _ => (0 : V)) p, Omega (omegaCore coreWitness) p⟫_ℝ ∂area) =
      (2 : ℝ) ^ 2 * ∫ p : Sphere, ⟪(fun _ => (0 : V)) p, coreWitness.val p⟫_ℝ ∂area :=
  weak_square_testing _ 2 (weakOmega_zero 2) coreWitness

end Input1OmegaCoreClosure1575
