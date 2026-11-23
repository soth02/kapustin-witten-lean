import Input2MovingGamma270
import Input2ActualAngularPrincipal268
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff BigOperators
namespace Input2AngularGammaSmoothSupport275

/-- One summand of the ambient polynomial Gamma extension is globally smooth:
the ambient coordinate `x j` times the actual principal applied to `f x`. -/
theorem contDiff_coord_smul_principal (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      ((x j : ℝ) : ℂ) • KWPairPrincipal314.principal j (f x)) := by
  have hcoord : ContDiff ℝ ∞ (fun x : Euc3 => x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hprin : ContDiff ℝ ∞ (fun x : Euc3 => Input2MovingGamma270.principalCLM j (f x)) :=
    (Input2MovingGamma270.principalCLM j).contDiff.comp hf
  have h := hcoord.smul hprin
  simpa only [Complex.coe_smul, Input2MovingGamma270.principalCLM_apply] using h

/-- The ambient polynomial Gamma extension is globally smooth, including at the origin. -/
theorem contDiff_ambient_gamma (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      Input2ActualRadialClifford268.radialGamma (fun j => x j) (f x)) := by
  unfold Input2ActualRadialClifford268.radialGamma
  exact ContDiff.sum (fun j _ => contDiff_coord_smul_principal f hf j)

/-- On the unit sphere, the actual radial Gamma has trivial kernel. -/
theorem radialGamma_sphere_eq_zero_iff (omega : Sphere3) (v : CValue) :
    Input2ActualRadialClifford268.radialGamma (fun j => (omega : Euc3) j) v = 0 ↔
      v = 0 := by
  constructor
  · intro h
    have hsq := Input2ActualAngularPrincipal268.radialGamma_sq_sphere omega v
    have h' : Input2ActualRadialClifford268.radialGamma (omega : Euc3) v = 0 := h
    rw [h', Input2ActualAngularPrincipal268.radialGamma_zero] at hsq
    exact neg_eq_zero.mp hsq.symm
  · intro h
    rw [h]
    exact Input2ActualAngularPrincipal268.radialGamma_zero _

/-- The spherical (subtype) supports of the extension and of `f` coincide. -/
theorem support_ambient_gamma_sphere (f : Euc3 → CValue) :
    Function.support (fun omega : Sphere3 =>
        Input2ActualRadialClifford268.radialGamma (fun j => (omega : Euc3) j)
          (f (omega : Euc3))) =
      Function.support (fun omega : Sphere3 => f (omega : Euc3)) := by
  ext omega
  simp only [Function.mem_support, ne_eq, radialGamma_sphere_eq_zero_iff]

theorem angular_gamma_smooth_support
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f) :
    let g : Euc3 → CValue := fun x =>
      Input2ActualRadialClifford268.radialGamma (fun j => x j) (f x)
    ContDiff ℝ ∞ g ∧
      tsupport (fun omega : Sphere3 => g (omega : Euc3)) =
        tsupport (fun omega : Sphere3 => f (omega : Euc3)) := by
  intro g
  refine ⟨contDiff_ambient_gamma f hf, ?_⟩
  exact congrArg closure (support_ambient_gamma_sphere f)

end Input2AngularGammaSmoothSupport275
