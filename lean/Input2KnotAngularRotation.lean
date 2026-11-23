import Input2PhysicalDefectModes
import Input2OrdinaryPhaseAlgebra139
import Input2ActualGammaL2Isometry998
open Input2OrdinaryPhaseAlgebra139 Input2ActualGammaL2Isometry998 Input2PolarTensorCore946
open Input2ActualRadialClifford268 KWSzaHtail258 MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def fibreRotation (c : ℝ) (hc : c^2=1) : CValue≃ₗᵢ[ℂ]CValue where
  toFun := Rc c 0
  invFun := Rc c 0
  left_inv v := by simpa only [neg_zero] using R_inv_left c 0 (by simpa using hc) v
  right_inv v := by simpa only [neg_zero] using R_inv_left c 0 (by simpa using hc) v
  map_add' v w := by
    apply cval_ext <;> intro r <;> simp [Rc] <;> ring
  map_smul' a v := by
    apply cval_ext <;> intro r <;> simp [Rc] <;> ring
  norm_map' v := norm_R c 0 (by simpa using hc) v

theorem fibre_commutes (c : ℝ) (hc : c^2=1) (n : Euc3) (v : CValue) :
    fibreRotation c hc (radialGamma n v) = radialGamma n (fibreRotation c hc v) := by
  simp only [radialGamma,map_sum,map_smul]
  apply Finset.sum_congr rfl;intro j _
  rw [show KWPairPrincipal314.principal j (fibreRotation c hc v)=fibreRotation c hc (KWPairPrincipal314.principal j v) from principal_R ..]

noncomputable def angularMap (c : ℝ) (hc : c^2=1) : Ang→L[ℂ]Ang :=
  (fibreRotation c hc).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 Input2PolarNullTransport925.sigma

theorem angularMap_ae (c : ℝ) (hc : c^2=1) (u : Ang) :
    angularMap c hc u =ᵐ[Input2PolarNullTransport925.sigma] fun n=>fibreRotation c hc (u n) :=
  (fibreRotation c hc).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp u

theorem angularMap_inv (c : ℝ) (hc : c^2=1) (u : Ang) : angularMap c hc (angularMap c hc u)=u := by
  apply Lp.ext
  filter_upwards [angularMap_ae c hc (angularMap c hc u),angularMap_ae c hc u] with n h1 h2
  rw [h1,h2]
  exact (fibreRotation c hc).left_inv _

noncomputable def angularRotation (c : ℝ) (hc : c^2=1) : Ang≃ₗᵢ[ℂ]Ang where
  toFun := angularMap c hc
  invFun := angularMap c hc
  left_inv := angularMap_inv c hc
  right_inv := angularMap_inv c hc
  map_add' := (angularMap c hc).map_add
  map_smul' := (angularMap c hc).map_smul
  norm_map' u := by
    rw [Lp.norm_def,Lp.norm_def];congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [angularMap_ae c hc u] with n h
    change ‖angularMap c hc u n‖=‖u n‖
    rw [h,(fibreRotation c hc).norm_map]

theorem commutes998 (c : ℝ) (hc : c^2=1) (u : Ang) :
    angularRotation c hc (gammaL2Equiv998 u)=gammaL2Equiv998 (angularRotation c hc u) := by
  apply Lp.ext
  filter_upwards [angularMap_ae c hc (gammaL2Equiv998 u),coeFn_gammaL2Fun998 u,
    coeFn_gammaL2Fun998 (angularRotation c hc u),angularMap_ae c hc u] with n h1 h2 h3 h4
  change angularMap c hc (gammaL2Equiv998 u) n=gammaL2Fun998 (angularRotation c hc u) n
  rw [h1,h3]
  change fibreRotation c hc (gammaL2Fun998 u n)=radialGamma (n:Euc3) (angularMap c hc u n)
  rw [h2,h4];exact fibre_commutes c hc _ _

end Input2KnotRecovery
