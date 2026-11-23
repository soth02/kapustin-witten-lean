import FrameConnectionSmoothness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Connection identities of the actual smooth ordered frame. The direction
index in omega is a reference-chart coordinate, not an orthonormal direction.
No independent derivative array, flatness, or Maurer--Cartan equation is supplied. -/
noncomputable section
namespace KWOrdinaryFrameConnection
open KWTargetApproximation
open scoped ContDiff

theorem frame_vector_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (a : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => frame d s q a) := by
  have hf := KWTargetFrameSmoothness.frame_smooth d hd s
    (fun q => (hg.2.2.2.2.2.2 q).2)
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ ℝ a).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hf)

private theorem inner_identity (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (q : BoundaryPoint) (a b : Fin 3) :
    dot (frame d s q a) (frame d s q b)=if a=b then 1 else 0 := by
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 q
  exact frame_inner d s q h0 h1 h2 a b

/-- Differentiate the actual orthogonality identity with genuine Frechet
derivatives; the connection is antisymmetric in its two frame indices. -/
theorem omega_skew (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (q : BoundaryPoint) (a b i : Fin 3) :
    omega d s q a b i = -omega d s q b a i := by
  have ha := ((frame_vector_smooth d hd s hg a).differentiable
    (by norm_num) q).hasFDerivAt
  have hb := ((frame_vector_smooth d hd s hg b).differentiable
    (by norm_num) q).hasFDerivAt
  have hak (k : Fin 3) : HasFDerivAt (fun z => frame d s z a k)
      ((ContinuousLinearMap.proj k).comp (fderiv ℝ (fun z => frame d s z a) q)) q :=
    (hasFDerivAt_pi'.mp ha) k
  have hbk (k : Fin 3) : HasFDerivAt (fun z => frame d s z b k)
      ((ContinuousLinearMap.proj k).comp (fderiv ℝ (fun z => frame d s z b) q)) q :=
    (hasFDerivAt_pi'.mp hb) k
  have hder := HasFDerivAt.sum (𝕜 := ℝ) (fun (k : Fin 3) (_hk : k∈Finset.univ) =>
    (hak k).mul (hbk k))
  have he : (fun z => ∑ k : Fin 3, frame d s z a k*frame d s z b k)=
      (fun _ : BoundaryPoint => if a=b then (1:ℝ) else 0) := by
    funext z
    exact inner_identity d s hg z a b
  have h := congrArg (fun L => L (basis i)) hder.fderiv
  rw [he,fderiv_const] at h
  have hz : omega d s q a b i + omega d s q b a i=0 := by
    simpa [omega,dot,ContinuousLinearMap.sum_apply,Finset.sum_add_distrib,mul_comm] using h.symm
  linarith

private theorem frame_expansion (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (q : BoundaryPoint) (v : BoundaryPoint) :
    v=∑ a : Fin 3, dot (frame d s q a) v • frame d s q a := by
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 q
  have horth := frameMatrix3_orthogonal d s q h0 h1 h2
  have horth' : frameMatrix3 d s q*(frameMatrix3 d s q).transpose=1 :=
    Matrix.mul_eq_one_comm.mp horth
  calc
    v=(frameMatrix3 d s q).mulVec ((frameMatrix3 d s q).transpose.mulVec v) := by
      rw [Matrix.mulVec_mulVec,horth',Matrix.one_mulVec]
    _=∑ a : Fin 3, dot (frame d s q a) v • frame d s q a := by
      ext k
      simp [Matrix.mulVec,dotProduct,dot,frameMatrix3,Finset.sum_apply,
        Pi.smul_apply,mul_comm]

/-- Expansion of the actual directional Frechet derivative. Smoothness under
ValidData is supplied by frame_vector_smooth; this algebraic expansion itself
only needs the complete orthonormal frame already present in ValidGeometry. -/
theorem frame_derivative_expansion (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (q : BoundaryPoint) (b i : Fin 3) :
    fderiv ℝ (fun z => frame d s z b) q (basis i)=
      ∑ a : Fin 3, omega d s q a b i • frame d s q a :=
  frame_expansion d s hg q _

end KWOrdinaryFrameConnection
