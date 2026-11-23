import Input3OneSidedWeightScalars
open KWTargetPerturbation KWMW268 KWOneSided419 KWFmu370 KWFprime255 KWHmu396 KWCut443
open KWA3OrdinaryParametrix Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedCut

noncomputable def dcoeff (μ y : ℝ) := scale y*mult μ y
noncomputable def vcoeff (μ : ℝ) (i : Fin 4) (y : ℝ) :=
  (rS1 y * deriv (mult μ) y)*((Pi.single i 1 : Point) (3:Fin 4))

theorem dcoeff_smooth (μ : ℝ) {y : ℝ} (h4 : y<4) : ContDiffAt ℝ ∞ (dcoeff μ) y :=
  (smooth_scale y).mul (smooth_mult μ h4)

theorem vcoeff_smooth (μ : ℝ) (i : Fin 4) {y : ℝ} (h4 : y<4) : ContDiffAt ℝ ∞ (vcoeff μ i) y :=
  (rS1_contDiff.contDiffAt.mul (smooth_derivative (fun _ h => smooth_mult μ h) h4)).mul contDiffAt_const

theorem weight_identity (μ : ℝ) {y : ℝ} (hy : 0<y) (hy4 : y<4) :
    (rS1 y)^(-μ)=mult μ y*(rS y)^(-μ) := by
  rw [mult,ratio_eq hy,Real.div_rpow (rS_pos hy hy4).le (rS1_pos hy).le,
    Real.rpow_neg (rS_pos hy hy4).le,Real.rpow_neg (rS1_pos hy).le]
  field_simp [(Real.rpow_pos_of_pos (rS_pos hy hy4) μ).ne',(Real.rpow_pos_of_pos (rS1_pos hy) μ).ne']

noncomputable def weighted (k : ℕ) (μ : ℝ) (v : MState k) (p : Point) :=
  (rS1 (p 3))^(-μ) • T268 k v p

theorem field_eq {k : ℕ} {μ : ℝ} (v : MState k) {p : Point} (hp : p∈Q0box k) :
    weighted k μ v p=mult μ (p 3) • hF k μ v p := by
  rw [weighted,hF,weight_identity μ hp.2.1 hp.2.2,smul_smul]

theorem field_derivative {k : ℕ} {μ : ℝ} (v : HmuSub k μ) {p : Point} (hp : p∈Q0box k) :
    DifferentiableAt ℝ (weighted k μ v) p ∧ ∀ i : Fin 4,
      rS1 (p 3) • fderiv ℝ (weighted k μ v) p (Pi.single i 1) =
        dcoeff μ (p 3) • ((p 3) • fderiv ℝ (hF k μ v) p (Pi.single i 1))+
        vcoeff μ i (p 3) • hF k μ v p := by
  let U := hF k μ v
  let m := fun t : Point => mult μ (t 3)
  have hd : DifferentiableAt ℝ U p := (v.property.2.1 p hp).differentiableAt ((KWMW268Seam.Q0box_open k).mem_nhds hp)
  have hc : HasDerivAt (mult μ) (deriv (mult μ) (p 3)) (p 3) :=
    ((smooth_mult μ hp.2.2).differentiableAt (by simp)).hasDerivAt
  let P : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (3:Fin 4)
  have hP : HasFDerivAt (fun p : Point => p 3) P p := P.hasFDerivAt
  have hm := hc.hasFDerivAt.comp p hP
  have hMm : DifferentiableAt ℝ m p := hm.differentiableAt
  have he : weighted k μ v =ᶠ[𝓝 p] (fun x => m x • U x) :=
    Filter.mem_of_superset ((KWMW268Seam.Q0box_open k).mem_nhds hp) (fun x hx => field_eq (μ:=μ) (v:MState k) hx)
  refine ⟨(hMm.smul hd).congr_of_eventuallyEq he,?_⟩
  intro i
  rw [he.fderiv_eq,fderiv_smul hMm hd,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_add,smul_smul,smul_smul,smul_smul]
  have hm' : fderiv ℝ m p (Pi.single i 1) = deriv (mult μ) (p 3)*((Pi.single i 1 : Point) (3:Fin 4)) := by
    rw [show fderiv ℝ m p = _ from hm.fderiv]
    change ((Pi.single i 1 : Point) (3:Fin 4)) • deriv (mult μ) (p 3) = _
    rw [smul_eq_mul,mul_comm]
  rw [hm']
  congr 1
  · congr 1
    dsimp only [m,dcoeff]
    rw [scale_eq hp.2.1];field_simp [hp.2.1.ne']
  · congr 1
    dsimp only [vcoeff];ring

end Input3OneSidedCut
