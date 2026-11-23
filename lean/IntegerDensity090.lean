/-
Packet 090, helper lane B.

Two independent deliverables, neither of which assumes any new coefficient,
integrability or positivity premise:

* **B1** the winding-`m` Hilbert/finite-density bridge.  The frozen 090 profile
  density `KWProfileData090.density090` equals a literal actual-Hilbert expression
  `meridianM090` written with the accepted 073 physical vectors `WR073` / `WI073`,
  for EVERY integer `m` and ARBITRARY real 24-vectors.  The proof is the accepted
  073 join specialized at the SUBSTITUTED arguments
  `aVec090 m h s u v ud = aVec055 h s u (m * v) ud` and
  `bVec090 m h s u v vd = bVec055 h s (m * u) v vd`; the two `Gamma055` cross terms
  are re-derived directly from the supplier clause `hG`, so they keep the UNSCALED
  `u` and `v` exactly as `density090` writes them.  `meridian_density074` is NOT
  instantiated: its Gamma terms carry the scaled vectors.

* **B2** the generic paired signed-density rotation invariance.  The accepted 076
  conditional identity `KWActualRot076.conditional_rotated_density076` with
  `Real.cos φ` / `Real.sin φ` replaced by ARBITRARY reals `c`, `s` constrained only
  by `c ^ 2 + s ^ 2 = 1`.  Nothing else changes; the `linear_combination` closing
  step consumes `hcs` in place of `Real.sin_sq_add_cos_sq`.

No `sorry`, no `axiom`, no stub.
-/
import HeightDerivative076
import HilbertRotation076
import CoefficientRotation076
import MeridianDensity074
import IntegerProfileData090

set_option autoImplicit false

noncomputable section

namespace KWLaneB090

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076 KWModeRot076

/-! ## B1.  The winding-`m` Hilbert bridge -/

/-- `Cphi055` is a literal `Fin 24` linear match map, so it commutes with a scalar. -/
theorem Cphi055_smul090 (c h s : ℝ) (x : Fin 24 → ℝ) (i : Fin 24) :
    Cphi055 h s (fun j => c * x j) i = c * Cphi055 h s x i := by
  fin_cases i <;> simp only [Cphi055] <;> ring

/-- The winding-`m` first physical vector: the accepted `WR073` with the azimuth
slot carrying `m * v`. -/
noncomputable def WRm090 (m : ℤ) (h s : ℝ) (u v ud : Fin 24 → ℝ) : ValueVec :=
  KWInterface073.WR073 h s u (fun j => (m : ℝ) * v j) ud

/-- The winding-`m` second physical vector: the accepted `WI073` with the azimuth
slot carrying `m * u`. -/
noncomputable def WIm090 (m : ℤ) (h s : ℝ) (u v vd : Fin 24 → ℝ) : ValueVec :=
  KWInterface073.WI073 h s (fun j => (m : ℝ) * u j) v vd

/-- The winding-`m` physical meridian density.  The two `gammaFiber` cross terms pair
against the UNSCALED lifted `u` and `v`, exactly as `density090` writes them. -/
noncomputable def meridianM090 (m : ℤ) (h s : ℝ) (u v ud vd : Fin 24 → ℝ) : ℝ :=
  ‖WRm090 m h s u v ud‖ ^ 2 + ‖WIm090 m h s u v vd‖ ^ 2
    + (@inner ℝ _ _ (gammaFiber (n073 h s) (WRm090 m h s u v ud)) (lift073 u))
    + (@inner ℝ _ _ (gammaFiber (n073 h s) (WIm090 m h s u v vd)) (lift073 v))

/-- The winding-`m` first density vector is the accepted `aVec055` at `(u, m * v)`. -/
theorem aVec090_eq090 (m : ℤ) (h s : ℝ) (u v ud : Fin 24 → ℝ) :
    KWProfileData090.aVec090 m h s u v ud
      = aVec055 h s u (fun j => (m : ℝ) * v j) ud := by
  funext i
  simp only [KWProfileData090.aVec090, aVec055, Cphi055_smul090]

/-- The winding-`m` second density vector is the accepted `bVec055` at `(m * u, v)`. -/
theorem bVec090_eq090 (m : ℤ) (h s : ℝ) (u v vd : Fin 24 → ℝ) :
    KWProfileData090.bVec090 m h s u v vd
      = bVec055 h s (fun j => (m : ℝ) * u j) v vd := by
  funext i
  simp only [KWProfileData090.bVec090, bVec055, Cphi055_smul090]

/-- The bridge for a general admissible `(h, s)`, conditional only on the accepted
073 supplier bundle. -/
theorem density_meridianM_general090 {h s : ℝ} (S : KWJoin073.Suppliers073 h s) (m : ℤ)
    (u v ud vd : Fin 24 → ℝ) :
    KWProfileData090.density090 m h s u v ud vd = meridianM090 m h s u v ud vd := by
  have hA : lift073 (KWProfileData090.aVec090 m h s u v ud) = WRm090 m h s u v ud := by
    rw [aVec090_eq090]
    exact KWJoin073.lift_aVec073 S u (fun j => (m : ℝ) * v j) ud
  have hB : lift073 (KWProfileData090.bVec090 m h s u v vd) = WIm090 m h s u v vd := by
    rw [bVec090_eq090]
    exact KWJoin073.lift_bVec073 S (fun j => (m : ℝ) * u j) v vd
  rw [KWProfileData090.density090, meridianM090,
    ← lift073_norm_sq (KWProfileData090.aVec090 m h s u v ud),
    ← lift073_norm_sq (KWProfileData090.bVec090 m h s u v vd),
    pair24055_eq_inner u (Gamma055 h s (KWProfileData090.aVec090 m h s u v ud)),
    pair24055_eq_inner v (Gamma055 h s (KWProfileData090.bVec090 m h s u v vd)),
    S.hG (KWProfileData090.aVec090 m h s u v ud),
    S.hG (KWProfileData090.bVec090 m h s u v vd), hA, hB,
    real_inner_comm (lift073 u) (gammaFiber (n073 h s) (WRm090 m h s u v ud)),
    real_inner_comm (lift073 v) (gammaFiber (n073 h s) (WIm090 m h s u v vd))]

/-- **B1.**  The unconditional winding-`m` Hilbert/finite-density bridge, for every
integer `m`, every admissible height and arbitrary real 24-vectors. -/
theorem density_meridianM090 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (m : ℤ)
    (u v ud vd : Fin 24 → ℝ) :
    KWProfileData090.density090 m h (Real.sqrt (1 - h ^ 2)) u v ud vd
      = meridianM090 m h (Real.sqrt (1 - h ^ 2)) u v ud vd := by
  have h1 : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr h1
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1.le
  exact density_meridianM_general090
    (KWMeridian073.suppliers_of_DMap073 hh0 hs hs2
      (KWMeridian074.D055_physical074 hh0 hs hs2)) m u v ud vd

/-! ## B2.  Generic paired signed-density rotation invariance -/

/-- **B2.**  The accepted 076 conditional density identity with the trigonometric pair
replaced by an arbitrary Pythagorean pair `(c, s)`. -/
theorem generic_rotated_density090 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (A B LU LV : ValueVec)
    (hWR : W075 vR r (w076 hh0 hh1 φ) = UH076 φ (c • A + (-s) • B))
    (hWI : W075 vI r (w076 hh0 hh1 φ) = UH076 φ (s • A + c • B))
    (hvR : valueOutput vR r (w076 hh0 hh1 φ) = UH076 φ (c • LU + (-s) • LV))
    (hvI : valueOutput vI r (w076 hh0 hh1 φ) = UH076 φ (s • LU + c • LV))
    (hgam : ∀ x : ValueVec, gammaFiber (nrot076 h φ) (UH076 φ x)
        = UH076 φ (gammaFiber (n073 h (s075 h)) x)) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = ‖A‖ ^ 2 + ‖B‖ ^ 2
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) A) LU)
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) B) LV) := by
  have hns : ∀ x : ValueVec, ‖x‖ ^ 2 = (@inner ℝ _ _ x x) :=
    fun x => (real_inner_self_eq_norm_sq x).symm
  simp only [E075, hWR, hWI, hvR, hvI, w076_coe]
  rw [KWLaneA076.UH076_norm_sq, KWLaneA076.UH076_norm_sq, hgam, hgam,
    KWLaneA076.UH076_inner, KWLaneA076.UH076_inner]
  simp only [hns, KWAngularOperator.gammaFiber_add, KWAngularOperator.gammaFiber_smul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination
    ((@inner ℝ _ _ A A) + (@inner ℝ _ _ B B)
      + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) A) LU)
      + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) B) LV)) * hcs

/-- **B2, specialized.**  The `gammaFiber` covariance hypothesis is discharged by the
accepted lane-b 076 theorem `gamma_cov076`, leaving only the four transport
hypotheses the parent supplies. -/
theorem generic_rotated_density090_final (vR vI : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (A B LU LV : ValueVec)
    (hWR : W075 vR r (w076 hh0 hh1 φ) = UH076 φ (c • A + (-s) • B))
    (hWI : W075 vI r (w076 hh0 hh1 φ) = UH076 φ (s • A + c • B))
    (hvR : valueOutput vR r (w076 hh0 hh1 φ) = UH076 φ (c • LU + (-s) • LV))
    (hvI : valueOutput vI r (w076 hh0 hh1 φ) = UH076 φ (s • LU + c • LV)) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = ‖A‖ ^ 2 + ‖B‖ ^ 2
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) A) LU)
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) B) LV) :=
  generic_rotated_density090 vR vI r hh0 hh1 φ c s hcs A B LU LV hWR hWI hvR hvI
    (fun x => KWLaneB076.gamma_cov076 h φ x)

end KWLaneB090

end

#print axioms KWLaneB090.density_meridianM090
#print axioms KWLaneB090.generic_rotated_density090
#print axioms KWLaneB090.generic_rotated_density090_final
