import Input1Case2Quotient
import Input1StepBIntertwiner
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors Input1StepAProjection
open Input1StepBOperator
open scoped Topology
namespace Input1Case23Vertical

def middleAmplitude : V →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (Complex.ofRealCLM.comp (EuclideanSpace.proj ((4 : Fin 8),(2 : Fin 3))) -
    Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj ((5 : Fin 8),(2 : Fin 3)))))

theorem middleAmplitude_eq (v : V) : middleAmplitude v = (sector3 v).2.2 := by
  change (2 : ℂ)⁻¹ * ((v (4,2) : ℂ) - Complex.I * (v (5,2) : ℂ)) = _ / 2
  ring

theorem slot_jets (psi : Space → V) (q : Space) (hq : 0 < q 2) (hd : DifferentiableAt ℝ psi q)
    (hs : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    ∀ j : Fin 3, P27 (fderiv ℝ psi q (sigma j)) = 0 := by
  have hopen : IsOpen {x : Space | 0 < x 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have e : (fun x => P27 (psi x)) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hq] with x hx using hs x hx
  have hf : fderiv ℝ (fun x => P27 (psi x)) q = P27.comp (fderiv ℝ psi q) :=
    (P27.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  intro j
  have h := congrArg (fun L : Space →L[ℝ] V => L (sigma j)) (hf.symm.trans e.fderiv_eq)
  simpa using h

theorem b3_rows (psi : Space → V) (q : Space) (hz : P27 (psi q) = 0)
    (hj : ∀ j : Fin 3, P27 (fderiv ℝ psi q (sigma j)) = 0) :
    let w := fderiv ℝ psi q (sigma 2)
    let z := psi q
    let φ := Input1Case2Quotient.phi q
    (sector2 (Xi2 psi q)).2.2 = (sector2 w).2.2 -
       (2 * (modelHiggs q 2 2 : ℂ)) * (sector2 z).2.2 - 2 * φ * (sector2 z).2.1 ∧
    (sector3 (Xi2 psi q)).2.2 = (sector3 w).2.2 + 4 * φ * (sector3 z).2.1 := by
  dsimp only
  obtain ⟨hz2,hz7⟩ := (P27_eq_zero_iff _).1 hz
  have h2 j := ((P27_eq_zero_iff _).1 (hj j)).1
  have h7 j := ((P27_eq_zero_iff _).1 (hj j)).2
  have n (j : Fin 3) : nablaCartesian psi q j = fderiv ℝ psi q (sigma j) +
      diagonalAd (axis (modelConnection q j 2)) (psi q) := by rw [← connection_axis]; rfl
  have ht : modelConnection q 2 2 = 0 := by rw [modelConnection_y_zero]; rfl
  have hphi : Input1Case2Quotient.phi q = (modelHiggs q 0 0 : ℂ) + Complex.I * (modelHiggs q 0 1 : ℂ) := by
    rw [Input1Case2Quotient.phi_model]
    have h1 := (higgs_components q).2.1
    have h0 : modelHiggs q 1 0 = -(modelHiggs q 0 1) := by
      rw [h1]; rfl
    rw [h0]; push_cast; ring
  constructor <;> apply Complex.ext <;>
    simp only [sector2,sector3,plus,middle,minus,o,beta,Xi2_model,n,potential,PiLp.add_apply,
      gamma1_r4,gamma1_r5,gamma2_r4,gamma2_r5,
      rho1_r4,rho1_r5,rho2_r4,rho2_r5,rho3_r4,rho3_r5,
      axis_ad0,axis_ad1,axis_ad2,plane_ad0,plane_ad1,plane_ad2,ht,hz2,hz7,h2,h7,hphi] <;>
    norm_num [Complex.div_re, Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] <;> ring

theorem amplitudes_vertical (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hd : DifferentiableAt ℝ psi q) (hXi : Xi2 psi q = 0)
    (hs : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    fderiv ℝ (fun x => (sector2 (psi x)).2.2) q (sigma 2) =
      (2 * (modelHiggs q 2 2 : ℂ)) * (sector2 (psi q)).2.2 +
        2 * Input1Case2Quotient.phi q * (sector2 (psi q)).2.1 ∧
    fderiv ℝ (fun x => (sector3 (psi x)).2.2) q (sigma 2) =
      -4 * Input1Case2Quotient.phi q * (sector3 (psi q)).2.1 := by
  obtain ⟨h2,h3⟩ := b3_rows psi q (hs q hq) (slot_jets psi q hq hd hs)
  rw [hXi] at h2 h3
  have z2 : (sector2 (0:V)).2.2 = 0 := by simp [sector2,plus,o]
  have z3 : (sector3 (0:V)).2.2 = 0 := by simp [sector3,middle,o]
  rw [z2] at h2
  rw [z3] at h3
  have app (L : V →L[ℝ] ℂ) : fderiv ℝ (fun x => L (psi x)) q (sigma 2) =
      L (fderiv ℝ psi q (sigma 2)) := by
    exact congrArg (fun T : Space →L[ℝ] ℂ => T (sigma 2)) (L.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  constructor
  · simp_rw [← Input1Case2Quotient.amplitude_eq] at h2 ⊢
    rw [app]
    linear_combination -h2
  · simp_rw [← middleAmplitude_eq] at h3 ⊢
    rw [app]
    linear_combination -h3

end Input1Case23Vertical

