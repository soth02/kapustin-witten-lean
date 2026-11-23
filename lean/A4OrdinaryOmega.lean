import A4OrdinaryConnection
import A4FrameExtraction
import OrdinaryFrameConnection
import SmallBendGeometry

noncomputable section
namespace KWA4OrdinaryOmega
open KWTargetApproximation KWMinimumTarget KWOrdinaryFrameConnection
open KWA4OrdinaryConnection KWA4FrameExtraction KWA4Fixtures
open scoped ContDiff BigOperators
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem frame_matrix_derivative_component (d : Data) (hd : ValidData d)
    (s : Amplitude) (hg : ValidGeometry d s) (q xi : BoundaryPoint) (r b : Fin 3) :
    (fderiv ℝ (frameMatrix3 d s) q xi) r b =
      (fderiv ℝ (fun z => frame d s z b) q xi) r := by
  have hQ := (KWTargetFrameSmoothness.frame_smooth d hd s
    (fun z => (hg.2.2.2.2.2.2 z).2)).differentiable (by norm_num) q
  have hf := (frame_vector_smooth d hd s hg b).differentiable (by norm_num) q
  have hm := ((hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hQ.hasFDerivAt) r)) b).fderiv
  have hv := ((hasFDerivAt_pi'.mp hf.hasFDerivAt) r).fderiv
  have hm' := congrArg (fun L : BoundaryPoint →L[ℝ] ℝ => L xi) hm
  have hv' := congrArg (fun L : BoundaryPoint →L[ℝ] ℝ => L xi) hv
  exact hm'.symm.trans hv'

theorem direction_basis_expansion (xi : BoundaryPoint) :
    xi = ∑ i : Fin 3, xi i • basis i := by
  ext k
  simp [basis,Pi.single_apply,Finset.sum_apply]

/-- Each entry of the actual matrix Q transpose dQ is the contraction of
the literal chart omega coefficients with the given boundary direction. -/
theorem matrix_body_entry (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (q xi : BoundaryPoint) (a b : Fin 3) :
    ((frameMatrix3 d s q).transpose * fderiv ℝ (frameMatrix3 d s) q xi) a b =
      ∑ i : Fin 3, xi i*omega d s q a b i := by
  have he : fderiv ℝ (fun z => frame d s z b) q xi =
      ∑ i : Fin 3, xi i • fderiv ℝ (fun z => frame d s z b) q (basis i) := by
    conv_lhs => rw [direction_basis_expansion xi]
    simp
  simp only [Matrix.mul_apply,Matrix.transpose_apply,
    frame_matrix_derivative_component d hd s hg q xi,he]
  simp only [frameMatrix3,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,omega,dot]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The one-half is necessary: axial uses doubled skew entries, whereas
omegaVector stores one entry from each actual antisymmetric pair. The skew
identity comes from the previously certified derivative of orthogonality. -/
theorem half_axial_eq_contractedOmega (d : Data) (hd : ValidData d)
    (s : Amplitude) (hg : ValidGeometry d s) (q xi : BoundaryPoint) :
    (1/2 : ℝ) • axial ((frameMatrix3 d s q).transpose *
      fderiv ℝ (frameMatrix3 d s) q xi) = contractedOmega d s q xi := by
  have hs (a b : Fin 3) :
      (∑ i : Fin 3, xi i*omega d s q a b i) =
        -(∑ i : Fin 3, xi i*omega d s q b a i) := by
    simp_rw [omega_skew d hd s hg q a b]
    simp [Finset.sum_neg_distrib]
  ext k
  fin_cases k <;>
    simp [axial,matrix_body_entry d hd s hg q xi,contractedOmega,omegaVector]
  all_goals first
    | rw [hs 1 2]; ring
    | rw [hs 2 0]; ring
    | rw [hs 0 1]; ring

/-- The actual small-bend supplier has no free derivative, orthogonality,
or body-rate hypothesis. -/
theorem small_ordinary_omega (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ q xi : BoundaryPoint,
        (1/2 : ℝ) • axial ((frameMatrix3 d s q).transpose *
          fderiv ℝ (frameMatrix3 d s) q xi) = contractedOmega d s q xi := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  exact ⟨rho,hrho,fun s hs q xi => half_axial_eq_contractedOmega d hd s (hg s hs).1 q xi⟩

end KWA4OrdinaryOmega
