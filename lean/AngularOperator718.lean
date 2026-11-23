import RadialFrame718
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialBind718
open KWKerRealSourceBindCore717 Set MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology

/-- The smooth numerator t*a_i on R=1. Unlike the singular Higgs coefficient,
this formula is smooth across the equator since Q2>=1. Taubes II.1.2 p10,
C1-BRIDGE RadialFactorization, in the original product frame. -/
noncomputable def scaledHiggs (p : Sphere) (i : Fin 3) : Space :=
  ![-((p.val 0^2-p.val 1^2) / (2*Q2 p)) • sigma 0
      - ((2*p.val 0*p.val 1) / (2*Q2 p)) • sigma 1,
    ((2*p.val 0*p.val 1) / (2*Q2 p)) • sigma 0
      - ((p.val 0^2-p.val 1^2) / (2*Q2 p)) • sigma 1,
    -((p.val 0^2+p.val 1^2+4*p.val 2^2) / (2*Q2 p)) • sigma 2] i

theorem scaledHiggs_continuous (i : Fin 3) : Continuous (fun p => scaledHiggs p i) := by
  have hQ : Continuous (fun p : Sphere => Q2 p) :=
    continuous_const.add ((continuous_tau.pow 2).div_const 3)
  have hd : ∀ p : Sphere, 2 * Q2 p ≠ 0 := fun p => mul_ne_zero (by norm_num) (Q2_pos p).ne'
  have h0 := continuous_coordinate (0 : Fin 3)
  have h1 := continuous_coordinate (1 : Fin 3)
  have h2 := continuous_coordinate (2 : Fin 3)
  fin_cases i <;> dsimp [scaledHiggs]
  · exact (((h0.pow 2).sub (h1.pow 2)).div (continuous_const.mul hQ) hd).neg.smul
      continuous_const |>.sub
      (((continuous_const.mul h0).mul h1).div (continuous_const.mul hQ) hd |>.smul continuous_const)
  · exact ((((continuous_const.mul h0).mul h1).div (continuous_const.mul hQ) hd).smul
      continuous_const).sub
      ((((h0.pow 2).sub (h1.pow 2)).div (continuous_const.mul hQ) hd).smul continuous_const)
  · exact (((((h0.pow 2).add (h1.pow 2)).add (continuous_const.mul (h2.pow 2))).div
      (continuous_const.mul hQ) hd).neg.smul continuous_const)

/-- The actual [a_i,xi], with its continuous zero extension at the excluded
equator. The inverse tau is multiplied by a core section BEFORE taking L2.
Taubes II.4.1 p22 and II.4.4 p24; same bridge row. -/
noncomputable def higgsAction (xi : Core) (p : Sphere) (i : Fin 3) : V :=
  diagonalAd (scaledHiggs p i) ((tau p)⁻¹ • xi.val p)

theorem higgsAction_continuous (xi : Core) (i : Fin 3) :
    Continuous (fun p => higgsAction xi p i) :=
  diagonalAd_continuous _ _ (scaledHiggs_continuous i) (core_hardy_continuous xi)

theorem modelHiggs_scaled (p : Sphere) (i : Fin 3) :
    modelHiggs p.val i = (tau p)⁻¹ • scaledHiggs p i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [scaledHiggs, modelHiggs, modelQ_on_sphere, tau, sigma,
      Fin.ext_iff, div_eq_mul_inv, mul_inv_rev] <;> ring

theorem diagonalAd_balance (a : Space) (c : ℝ) (v : V) :
    diagonalAd a (c • v) = diagonalAd (c • a) v := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring

theorem higgsAction_source (xi : Core) (p : Splus) (i : Fin 3) :
    higgsAction xi p.val i = diagonalAd (modelHiggs p.val.val i) (xi.val p.val) := by
  rw [modelHiggs_scaled]
  exact diagonalAd_balance _ _ _

/-- Original-frame angular part of Xi at R=1, obtained by replacing the
three Cartesian covariant derivatives in II.4.1 by their tangent parts.
The order is d_t + gamma1*d_z1 + gamma2*d_z2 + rho_i*[a_i,.].
Taubes p22 II.4.1; C1-BRIDGE RadialFactorization. -/
noncomputable def angularOriginal (xi : Core) (p : Sphere) : V :=
  nablaS xi p 2 + gamma1 (nablaS xi p 0) + gamma2 (nablaS xi p 1) +
    rho1 (higgsAction xi p 0) + rho2 (higgsAction xi p 1) + rho3 (higgsAction xi p 2)

theorem angularOriginal_continuous (xi : Core) : Continuous (angularOriginal xi) :=
  (((((nablaS_continuous xi 2).add (gamma1.continuous.comp (nablaS_continuous xi 0))).add
    (gamma2.continuous.comp (nablaS_continuous xi 1))).add
    (rho1.continuous.comp (higgsAction_continuous xi 0))).add
    (rho2.continuous.comp (higgsAction_continuous xi 1))).add
    (rho3.continuous.comp (higgsAction_continuous xi 2))

/-- Omega in the RIGHT-U frame: B U^{-1}, not U^{-1} B and not U B U^{-1}.
B is the literal original-frame tangential part of Xi. At R=1 the radial
derivative of a radially constant U^{-1}xi vanishes. Taubes p24 II.4.4;
C1-BRIDGE rows RadialFactorization and OmegaSymmetric. -/
noncomputable def Omega (xi : Core) : Sphere → V := angularOriginal (UinvCore xi)

theorem Omega_continuous (xi : Core) : Continuous (Omega xi) :=
  angularOriginal_continuous (UinvCore xi)

theorem Omega_right_frame (xi : Core) : Omega (UCore xi) = angularOriginal xi := by
  unfold Omega; rw [UCore_inverse]

/-- Actual round L2, with the 717 Euclidean fibre and open-upper area.
Taubes p24 LS, C1-BRIDGE OmegaSymmetric; no completion assertion about HS. -/
abbrev AngularL2 := Lp V 2 area

noncomputable def continuousL2 (f : Sphere → V) (hf : Continuous f) : AngularL2 :=
  (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).toLp f

theorem continuousL2_inner (f g : Sphere → V) (hf : Continuous f) (hg : Continuous g) :
    ⟪continuousL2 f hf, continuousL2 g hg⟫_ℝ = ∫ p : Sphere, ⟪f p, g p⟫_ℝ ∂area := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).coeFn_toLp,
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).coeFn_toLp] with p hp hq
  rw [show (continuousL2 f hf) p = f p from hp, show (continuousL2 g hg) p = g p from hq]

/-- Inclusion of the fixed 717 core into round L2; C1-BRIDGE OmegaSymmetric. -/
noncomputable def coreL2 (xi : Core) : AngularL2 := continuousL2 xi.val (core_continuous xi)
/-- Concrete Omega with its square-integrable output proved above. -/
noncomputable def omegaL2 (xi : Core) : AngularL2 := continuousL2 (Omega xi) (Omega_continuous xi)

theorem coreL2_inner (xi eta : Core) : ⟪coreL2 xi, coreL2 eta⟫_ℝ = corePairing xi eta :=
  continuousL2_inner xi.val eta.val (core_continuous xi) (core_continuous eta)

/-- CLOSED literature proposition, not a proof or axiom: core restriction of
the symmetric Omega in Taubes p24, sentence following II.4.4.
C1-BRIDGE OmegaSymmetric. Both maps and the round L2 pairing are fixed. -/
noncomputable def ISymmetryCore : Prop :=
  KWKerRealImports715.OmegaSymmetric coreL2 omegaL2

theorem ISymmetryCore_integral_iff : ISymmetryCore ↔
    ∀ xi eta : Core, (∫ p : Sphere, ⟪Omega xi p, eta.val p⟫_ℝ ∂area) =
      ∫ p : Sphere, ⟪xi.val p, Omega eta p⟫_ℝ ∂area := by
  unfold ISymmetryCore KWKerRealImports715.OmegaSymmetric coreL2 omegaL2
  simp only [continuousL2_inner]

end KWKerRealRadialBind718
