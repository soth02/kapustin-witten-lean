import KerRealA1InteriorRegularityImport759
import Input1StepANablaXi066
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719
open Input1StepAAdProd066
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory Set
open scoped ContDiff Topology
namespace Input1ConeHReg

abbrev U24 := EuclideanSpace ℝ (Fin 24)
def pack : V ≃ₗᵢ[ℝ] U24 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : Fin 8 × Fin 3 ≃ Fin 24)
def chart : Space ≃L[ℝ] SpatialPoint := EuclideanSpace.equiv (Fin 3) ℝ
def coeff : Fin 3 → V →L[ℝ] V := ![gamma1,gamma2,ContinuousLinearMap.id ℝ V]
def zeroth (q : Space) : V →L[ℝ] V :=
  adBilinear (modelConnection q 2) + gamma1.comp (adBilinear (modelConnection q 0)) +
  gamma2.comp (adBilinear (modelConnection q 1)) + rho1.comp (adBilinear (modelHiggs q 0)) +
  rho2.comp (adBilinear (modelHiggs q 1)) + rho3.comp (adBilinear (modelHiggs q 2))

theorem original (F : Space → V) (q : Space) : Xi2 F q =
    (∑ j : Fin 3, coeff j (fderiv ℝ F q (sigma j))) + zeroth q (F q) := by
  rw [Fin.sum_univ_three]
  change _ = gamma1 (fderiv ℝ F q (sigma 0)) + gamma2 (fderiv ℝ F q (sigma 1)) +
    fderiv ℝ F q (sigma 2) + _
  simp only [Xi2,nablaCartesian,map_add,zeroth,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,adBilinear_apply]
  abel

theorem zeroth_const (q : Space) (v : V) : zeroth q v = Xi2 (fun _ => v) q := by
  rw [original]; simp
theorem zeroth_smooth : ContDiffOn ℝ ∞ zeroth {q : Space | 0 < q 2} := by
  apply contDiffOn_clm_apply.mpr
  intro v q hq
  have a (j : Fin 3) : ContDiffAt ℝ ∞ (fun x => diagonalAd (modelConnection x j) v) q :=
    diagonalAd_smooth_at (connection_smooth_at hq j) contDiffAt_const
  have h (j : Fin 3) : ContDiffAt ℝ ∞ (fun x => diagonalAd (modelHiggs x j) v) q :=
    diagonalAd_smooth_at (higgs_smooth_at hq j) contDiffAt_const
  exact ((((((a 2).add (gamma1.contDiff.contDiffAt.comp q (a 0))).add
    (gamma2.contDiff.contDiffAt.comp q (a 1))).add (rho1.contDiff.contDiffAt.comp q (h 0))).add
    (rho2.contDiff.contDiffAt.comp q (h 1))).add (rho3.contDiff.contDiffAt.comp q (h 2))).contDiffWithinAt

theorem symbol_frame (xi : SpatialPoint) (v : V) :
    (∑ j : Fin 3, xi j • coeff j v) = frame 1 (chart.symm xi) v := by
  rw [Fin.sum_univ_three]
  change xi 0 • gamma1 v + xi 1 • gamma2 v + xi 2 • v =
    xi 2 • v + (1*xi 0) • gamma1 v + (1*xi 1) • gamma2 v
  simp only [one_mul]; abel

theorem elliptic (xi : SpatialPoint) (hx : xi ≠ 0) :
    Function.Bijective (fun v : V => ∑ j : Fin 3, xi j • coeff j v) := by
  let q := chart.symm xi
  let k := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
  have kpos : 0 < k := by
    by_contra! h
    change q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≤ 0 at h
    have h0 : q 0 = 0 := by by_contra hn; nlinarith [sq_pos_of_ne_zero hn,sq_nonneg (q 1),sq_nonneg (q 2)]
    have h1 : q 1 = 0 := by by_contra hn; nlinarith [sq_pos_of_ne_zero hn,sq_nonneg (q 0),sq_nonneg (q 2)]
    have h2 : q 2 = 0 := by by_contra hn; nlinarith [sq_pos_of_ne_zero hn,sq_nonneg (q 0),sq_nonneg (q 1)]
    apply hx; funext j; fin_cases j
    · exact h0
    · exact h1
    · exact h2
  simp_rw [symbol_frame]
  have left (v : V) : k⁻¹ • frame (-1) q (frame 1 q v) = v := by
    rw [frame_inverse_numerator]; change k⁻¹ • k • v = _; rw [inv_smul_smul₀ kpos.ne']
  have right (v : V) : frame 1 q (frame (-1) q (k⁻¹ • v)) = v := by
    rw [frame_inverse_numerator']; change k • k⁻¹ • v = _; rw [smul_inv_smul₀ kpos.ne']
  constructor
  · intro a b hab
    change frame 1 q a = frame 1 q b at hab
    exact (left a).symm.trans ((congrArg (fun v => k⁻¹ • frame (-1) q v) hab).trans (left b))
  · intro v; exact ⟨_,right v⟩

end Input1ConeHReg
