import A1ScaledPolynomial

/-! Uniform assembly from explicit finite geometry and scaled-background
bounds. These inputs concern actual functions; the desired coefficient norm
bound and coefficient identity are not hypotheses. -/
noncomputable section
namespace KWA1BoundAssembly
open KWA1ScaledAlgebra KWA1ScaledPolynomial KWA1JetCoefficients
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWAlignedAugmentedSource KWA1PullbackJets
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

private theorem identity_norm : ‖(1:Mat)‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  simp [Matrix.one_apply]
  split_ifs <;> norm_num

/-- All constants precede the geometry, background values, and correction
jets. Only normalized matrix/background entries are bounded. -/
theorem scaled_coefficient_bound (M C:ℝ) (hM:0≤M) (hC:0≤C) :
    ∃L:ℝ,0≤L ∧ ∀r:ℝ,0≤r → r≤1 → ∀J K:Mat,
      ∀D:Fin 4→Mat, ∀Z Z0:Background,
      ‖J-1‖≤C*r → ‖K-1‖≤C*r → ‖D‖≤C*r →
      ‖Z-Z0‖≤C*r → ‖Z0‖≤M →
      ‖evaluate (J,K,D,Z)-evaluate (1,1,0,Z0)‖≤L*r := by
  obtain ⟨L,hL,hLip⟩:=coefficient_lipschitz (C+M+2)
  refine ⟨L*C,mul_nonneg hL hC,?_⟩
  intro r hr hr1 J K D Z Z0 hJ hK hD hZ hZ0
  have hCr:C*r≤C:=by nlinarith
  have hJ0:‖J‖≤C+M+2:=by
    have hh:‖J‖≤‖J-1‖+‖(1:Mat)‖:=by
      simpa only [sub_add_cancel] using norm_add_le (J-1) (1:Mat)
    linarith [identity_norm]
  have hK0:‖K‖≤C+M+2:=by
    have hh:‖K‖≤‖K-1‖+‖(1:Mat)‖:=by
      simpa only [sub_add_cancel] using norm_add_le (K-1) (1:Mat)
    linarith [identity_norm]
  have hD0:‖D‖≤C+M+2:=by linarith
  have hZ1:‖Z‖≤C+M+2:=by
    have hh:‖Z‖≤‖Z-Z0‖+‖Z0‖:=by
      simpa only [sub_add_cancel] using norm_add_le (Z-Z0) Z0
    linarith
  have hq:‖((J,K,D,Z):Input)‖≤C+M+2:=by
    change max ‖J‖ (max ‖K‖ (max ‖D‖ ‖Z‖))≤_
    exact max_le hJ0 (max_le hK0 (max_le hD0 hZ1))
  have hq0:‖(((1:Mat),(1:Mat),0,Z0):Input)‖≤C+M+2:=by
    change max ‖(1:Mat)‖ (max ‖(1:Mat)‖ (max ‖(0:Fin 4→Mat)‖ ‖Z0‖))≤_
    simp only [norm_zero]
    have hi:‖(1:Mat)‖≤C+M+2:=by linarith [identity_norm]
    exact max_le hi (max_le hi (max_le (by positivity) (by linarith)))
  have hd:‖((J,K,D,Z):Input)-(1,1,0,Z0)‖≤C*r:=by
    change max ‖J-1‖ (max ‖K-1‖ (max ‖D-0‖ ‖Z-Z0‖))≤_
    rw [sub_zero]
    exact max_le hJ (max_le hK (max_le hD hZ))
  calc
    _≤L*‖((J,K,D,Z):Input)-(1,1,0,Z0)‖:=hLip _ _ hq hq0
    _≤L*(C*r):=mul_le_mul_of_nonneg_left hd hL
    _=(L*C)*r:=by ring

/-- The active set may be the concrete boundary window below height4Y.
Outside it exact input equality replaces a bound on the unbounded static
background. This theorem leaves every upstream geometric/scalar bound
visible, while deriving the actual global coefficient estimate. -/
theorem actual_coefficient_bound (d:Data) (active:Set Point) (M C rho0:ℝ)
    (hM:0≤M) (hC:0≤C) (hrho:0<rho0)
    (hstatic:∀p∈halfSpace,p∈active →
      ‖p 3 • correctionValue (staticBackground d) p‖≤M)
    (hfinite:∀s:Amplitude,amplitudeSize s<rho0 → ∀p∈halfSpace,
      ‖jacobian (alignment d s) p-1‖≤C*amplitudeSize s ∧
      ‖jacobian (Function.invFun (alignment d s)) (alignment d s p)-1‖≤C*amplitudeSize s ∧
      ‖p 3 • jacobianJet (Function.invFun (alignment d s)) (alignment d s p)‖≤C*amplitudeSize s ∧
      ‖p 3 • correctionValue (approximation d s) (alignment d s p)-
        p 3 • correctionValue (staticBackground d) p‖≤C*amplitudeSize s)
    (hinactive:∀s:Amplitude,amplitudeSize s<rho0 → ∀p∈halfSpace,
      p∉active → actualInput d s p=referenceInput d p) :
    ∃L:ℝ,0≤L ∧ ∃rho:ℝ,0<rho ∧ rho≤rho0 ∧
      ∀s:Amplitude,amplitudeSize s<rho → ∀p∈halfSpace,
        ‖differenceCoefficients d s p‖≤L*amplitudeSize s := by
  obtain ⟨L,hL,hbound⟩:=scaled_coefficient_bound M C hM hC
  refine ⟨L,hL,min rho0 1,lt_min hrho (by norm_num),min_le_left _ _,?_⟩
  intro s hs p hp
  have hs0:amplitudeSize s<rho0:=hs.trans_le (min_le_left _ _)
  have hs1:amplitudeSize s≤1:=(hs.trans_le (min_le_right _ _)).le
  have hsn:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  rw [KWA1ScaledAlgebra.actual_scaled_difference]
  by_cases ha:p∈active
  · obtain ⟨hJ,hK,hD,hZ⟩:=hfinite s hs0 p hp
    exact hbound (amplitudeSize s) hsn hs1 _ _ _ _ _ hJ hK hD hZ (hstatic p hp ha)
  · rw [hinactive s hs0 p hp ha,sub_self,norm_zero]
    exact mul_nonneg hL hsn

end KWA1BoundAssembly
