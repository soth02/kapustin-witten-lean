import KerRealFaceGreenExpansion962
import KerRealWeightedFaceCollapse961
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace KerRealIntegratedFaceGreen964
abbrev Face := Fin 2 → ℝ
abbrev Z := KerRealE1SymbolBridge924.Z
noncomputable def faceFlux (phi : Z → ℝ) (eps : ℝ)
    (j : Fin 3) (positive : Bool) : ℝ :=
  KerRealFaceGreenExpansion962.sign positive *
    ∫ w in KerRealCubicalFaceScaling958.faceCube eps,
      KerRealGreenDifferential954.greenField phi
        (Fin.insertNth j (KerRealFaceGreenExpansion962.sign positive * eps) w) j
        ∂(volume : Measure Face)
noncomputable def valueTerm (phi : Z → ℝ) (eps : ℝ)
    (j : Fin 3) (positive : Bool) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ w in KerRealCubicalFaceScaling958.faceCube 1,
    KerRealWeightedFaceCollapse961.weight w *
      phi (KerRealWeightedFaceCollapse961.facePoint j positive eps w)
      ∂(volume : Measure Face)
noncomputable def derivativeTerm (phi : Z → ℝ) (eps : ℝ)
    (j : Fin 3) (positive : Bool) : ℝ :=
  (eps * KerRealFaceGreenExpansion962.sign positive / (4 * Real.pi)) *
    ∫ w in KerRealCubicalFaceScaling958.faceCube 1,
      KerRealE1SymbolBridge924.coordDeriv phi
        (KerRealWeightedFaceCollapse961.facePoint j positive eps w) j /
        KerRealFaceGreenExpansion962.rho w ∂(volume : Measure Face)

/-- The 962 signed offset is the 958/961 Bool offset. -/
theorem sign_mul_eps (positive : Bool) (eps : ℝ) :
    KerRealFaceGreenExpansion962.sign positive * eps = if positive then eps else -eps := by
  cases positive <;> simp [KerRealFaceGreenExpansion962.sign]

/-- The 961 face point is the 962 face point. -/
theorem facePoint_eq (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) :
    KerRealWeightedFaceCollapse961.facePoint j positive eps w =
      KerRealFaceGreenExpansion962.facePoint j positive eps w := by
  unfold KerRealWeightedFaceCollapse961.facePoint KerRealFaceGreenExpansion962.facePoint
  rw [sign_mul_eps]

/-- The 961 weight is `1 / rho ^ 3` for the 962 square-root `rho`. -/
theorem weight_eq (w : Face) :
    KerRealWeightedFaceCollapse961.weight w = 1 / KerRealFaceGreenExpansion962.rho w ^ 3 := rfl

theorem rho_pos (w : Face) : 0 < KerRealFaceGreenExpansion962.rho w := by
  unfold KerRealFaceGreenExpansion962.rho
  exact Real.sqrt_pos.2 (by positivity)

theorem rho_continuous : Continuous KerRealFaceGreenExpansion962.rho := by
  have hin : Continuous (fun w : Face => 1 + (w 0)^2 + (w 1)^2) :=
    (continuous_const.add ((continuous_apply 0).pow 2)).add ((continuous_apply 1).pow 2)
  exact hin.sqrt

/-- Physical-face integrability of the actual Green component (958). -/
theorem green_integrableOn (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (eps : ℝ) (heps : 0 < eps) (j : Fin 3) (positive : Bool) :
    IntegrableOn (fun w : Face => KerRealGreenDifferential954.greenField phi
      (Fin.insertNth j (KerRealFaceGreenExpansion962.sign positive * eps) w) j)
      (KerRealCubicalFaceScaling958.faceCube eps) (volume : Measure Face) := by
  have h := KerRealCubicalFaceScaling958.green_face_integral_scale phi hphi eps heps j positive
  dsimp only at h
  rw [sign_mul_eps]
  exact h.1

/-- Fixed-square integrability of the weighted value term (961). -/
theorem value_integrableOn (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (eps : ℝ) (heps : 0 < eps) (j : Fin 3) (positive : Bool) :
    IntegrableOn (fun w : Face => KerRealWeightedFaceCollapse961.weight w *
      phi (KerRealWeightedFaceCollapse961.facePoint j positive eps w))
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) :=
  (KerRealWeightedFaceCollapse961.weighted_face_collapse phi hphi hc j positive).2.1 eps heps

/-- Fixed-square integrability of the derivative term: continuous integrand, `rho ≥ 1 > 0`. -/
theorem deriv_integrableOn (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (eps : ℝ) (j : Fin 3) (positive : Bool) :
    IntegrableOn (fun w : Face => KerRealE1SymbolBridge924.coordDeriv phi
      (KerRealWeightedFaceCollapse961.facePoint j positive eps w) j /
        KerRealFaceGreenExpansion962.rho w)
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) := by
  have hD : Continuous (fun q : Z => KerRealE1SymbolBridge924.coordDeriv phi q j) :=
    (KerRealNewtonianTestIntegrability944.contDiff_coordDeriv hphi j).continuous
  exact ((hD.comp (KerRealWeightedFaceCollapse961.facePoint_continuous_w j positive eps)).div
    rho_continuous (fun w => (rho_pos w).ne')).continuousOn.integrableOn_compact
    KerRealWeightedFaceCollapse961.faceCube_one_compact

/-- Per-face signed identity at a positive radius. -/
theorem face_identity (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (eps : ℝ) (heps : 0 < eps) (j : Fin 3) (positive : Bool) :
    faceFlux phi eps j positive = valueTerm phi eps j positive +
      derivativeTerm phi eps j positive := by
  have h := KerRealCubicalFaceScaling958.green_face_integral_scale phi hphi eps heps j positive
  dsimp only at h
  have hpt : ∀ w : Face,
      eps ^ 2 * KerRealFaceGreenExpansion962.sign positive *
          KerRealGreenDifferential954.greenField phi
            (Fin.insertNth j (if positive then eps else -eps) (eps • w)) j =
        (1 / (4 * Real.pi)) * (KerRealWeightedFaceCollapse961.weight w *
            phi (KerRealWeightedFaceCollapse961.facePoint j positive eps w)) +
          (eps * KerRealFaceGreenExpansion962.sign positive / (4 * Real.pi)) *
            (KerRealE1SymbolBridge924.coordDeriv phi
              (KerRealWeightedFaceCollapse961.facePoint j positive eps w) j /
              KerRealFaceGreenExpansion962.rho w) := by
    intro w
    have hQ : Fin.insertNth j (if positive then eps else -eps) (eps • w) =
        KerRealFaceGreenExpansion962.facePoint j positive eps w := by
      unfold KerRealFaceGreenExpansion962.facePoint
      rw [sign_mul_eps]
    rw [hQ, facePoint_eq,
      KerRealFaceGreenExpansion962.pointwise_face_green phi hphi hc eps heps j positive w,
      weight_eq]
    ring
  unfold faceFlux valueTerm derivativeTerm
  rw [sign_mul_eps positive eps, h.2.2, ← mul_assoc, mul_comm (KerRealFaceGreenExpansion962.sign positive),
    ← integral_const_mul, integral_congr_ae (ae_of_all _ hpt),
    integral_add (Integrable.const_mul (value_integrableOn phi hphi hc eps heps j positive) _)
      (Integrable.const_mul (deriv_integrableOn phi hphi eps j positive) _),
    integral_const_mul, integral_const_mul]

theorem signed_face_integral_decomposition
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (eps : ℝ) (heps : 0 < eps) (j : Fin 3) (positive : Bool) :
    IntegrableOn (fun w : Face => KerRealGreenDifferential954.greenField phi
      (Fin.insertNth j (KerRealFaceGreenExpansion962.sign positive * eps) w) j)
      (KerRealCubicalFaceScaling958.faceCube eps) (volume : Measure Face) ∧
    IntegrableOn (fun w : Face => KerRealWeightedFaceCollapse961.weight w *
      phi (KerRealWeightedFaceCollapse961.facePoint j positive eps w))
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) ∧
    IntegrableOn (fun w : Face => KerRealE1SymbolBridge924.coordDeriv phi
      (KerRealWeightedFaceCollapse961.facePoint j positive eps w) j /
        KerRealFaceGreenExpansion962.rho w)
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) ∧
    faceFlux phi eps j positive = valueTerm phi eps j positive +
      derivativeTerm phi eps j positive :=
  ⟨green_integrableOn phi hphi eps heps j positive,
    value_integrableOn phi hphi hc eps heps j positive,
    deriv_integrableOn phi hphi eps j positive,
    face_identity phi hphi hc eps heps j positive⟩

theorem inward_six_face_decomposition
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (eps : ℝ) (heps : 0 < eps) :
    -(∑ j : Fin 3, ∑ positive : Bool, faceFlux phi eps j positive) =
      -(∑ j : Fin 3, ∑ positive : Bool, valueTerm phi eps j positive) -
      (∑ j : Fin 3, ∑ positive : Bool, derivativeTerm phi eps j positive) := by
  simp only [face_identity phi hphi hc eps heps, Finset.sum_add_distrib]
  ring
end KerRealIntegratedFaceGreen964
