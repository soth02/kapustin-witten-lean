import EP45S1464
import DDelta475
import ChargeTwoModel
set_option autoImplicit false
noncomputable section
namespace KWEP2479
open KWCoordinateLaplacian KWMinimumTarget KWTargetApproximation
open scoped Topology
noncomputable def model (p : Point) : Real :=
  Real.log (p.2.2 * (p.1^2 + p.2.1^2 + 4/3*p.2.2^2))
noncomputable def diff (d : Data) (p : Point) : Real := d.scalar p - model p

theorem model_eq (p : Point) : model p = KWEndScalarTransfer.modelScalar p := by
  rw [KWChargeTwoModel.modelScalar_eq]
  unfold model KWChargeTwoModel.amplitude
  congr 2
  ring

theorem planar_four (p : Point) :
    ‖KWEndCollarGeometry.planar p‖^4 = (p.1^2+p.2.1^2)^2 := by
  rw [show (4:Nat)=2*2 by norm_num, pow_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [KWEndCollarGeometry.planar, pow_two]

theorem D_EI1 (p : Point) (hy : 0 < p.2.2) :
    laplacian model p + (p.1^2+p.2.1^2)^2 * Real.exp (-2*model p) = 0 := by
  have hm : model = KWEndScalarTransfer.modelScalar := funext model_eq
  rw [hm, ← planar_four]
  exact KWChargeTwoModel.model_equation p hy

theorem D_pot (d : Data) (p : Point) :
    KWPolynomialKWReconstruction.potential (roots d) p =
      (p.1^2+p.2.1^2)^2 - 2*d.a^2*(p.1^2-p.2.1^2)+d.a^4 := by
  simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential,
    roots, Fin.prod_univ_succ]
  ring

theorem D_S1 (d : Data) (hS : S1 d) (p : Point) (hy : 0 < p.2.2) :
    laplacian d.scalar p + ((p.1^2+p.2.1^2)^2 - 2*d.a^2*(p.1^2-p.2.1^2)+d.a^4) *
      Real.exp (-2*d.scalar p) = 0 := by
  have he := hS p hy
  unfold scalarResidual at he
  rw [D_pot] at he
  exact he

theorem slice_C2 (f : Real → Real) (t : Real) (hf : ContDiffAt Real 2 f t) :
    SliceRegular1 f t := by
  constructor
  · exact (hf.eventually (by norm_num)).mono (fun x hx => hx.differentiableAt (by norm_num))
  · have hd : ContDiffAt Real 1 (fderiv Real f) t := hf.fderiv_right (by norm_num)
    exact (hd.differentiableAt (by norm_num)).clm_apply (differentiableAt_const 1)

theorem scalar_regular (d : Data) (hs : ScalarSmooth d) (p : Point) (hy : 0 < p.2.2) :
    SliceRegular d.scalar p := by
  have hc := KWEnergyStepC3H2Model315.DDelta475.contDiffAt_two_of_scalarSmooth d hs p hy
  exact ⟨slice_C2 _ _ (hc.comp p.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))),
    slice_C2 _ _ (hc.comp p.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))),
    slice_C2 _ _ (hc.comp p.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))⟩

theorem E_P1 (d : Data) (hs : ScalarSmooth d) (hS : S1 d) (p : Point) (hy : 0 < p.2.2) :
    laplacian (diff d) p = Real.exp (-2*model p) *
      ((p.1^2+p.2.1^2)^2 - ((p.1^2+p.2.1^2)^2-2*d.a^2*(p.1^2-p.2.1^2)+d.a^4)*
        Real.exp (-2*diff d p)) := by
  have hreg : SliceRegular model p := by
    have hm : model = KWEndScalarTransfer.modelScalar := funext model_eq
    rw [hm]; exact KWChargeTwoModel.model_sliceRegular p hy
  have hl := laplacian_sub (scalar_regular d hs p hy) hreg
  have h1 := D_S1 d hS p hy
  have h2 := D_EI1 p hy
  have he : Real.exp (-2*d.scalar p) = Real.exp (-2*model p)*Real.exp (-2*diff d p) := by
    rw [← Real.exp_add]
    congr 1
    unfold diff
    ring
  rw [he] at h1
  change laplacian (diff d) p = _ at hl
  rw [hl]
  nlinarith only [h1,h2]
end KWEP2479
