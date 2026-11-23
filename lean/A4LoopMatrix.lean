import StaticMonodromy
import A4GaugeComposition

noncomputable section
namespace KWA4LoopMatrix
open KWTargetBoundary Set
local instance : NormedAddCommGroup Mat2 := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat2 := Matrix.normedSpace

theorem matrix_mul_within (f g : ℝ → Mat2) (df dg : Mat2) (S : Set ℝ) (t : ℝ)
    (hf : HasDerivWithinAt f df S t) (hg : HasDerivWithinAt g dg S t) :
    HasDerivWithinAt (fun x => f x*g x) (df*g t+f t*dg) S t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  have h := HasDerivWithinAt.sum (u:=Finset.univ) (fun k _ =>
    ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hf i) k).mul
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hg k) j)))
  simpa [Matrix.mul_apply,Finset.sum_add_distrib] using h

theorem matrix_mul_regular (f g : ℝ → Mat2) (S : Set ℝ)
    (hf : ContDiffOn ℝ 1 f S) (hg : ContDiffOn ℝ 1 g S) :
    ContDiffOn ℝ 1 (fun x => f x*g x) S := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ 1 (fun x => ∑ k : Fin 2, f x i k * g x k j) S
  apply ContDiffOn.sum
  intro k _
  exact ((contDiffOn_pi.mp (contDiffOn_pi.mp hf i) k).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp hg k) j))

theorem unitary_mul (U V : Mat2) (hU : U.conjTranspose*U=1)
    (hV : V.conjTranspose*V=1) : (U*V).conjTranspose*(U*V)=1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = V.conjTranspose*(U.conjTranspose*U)*V := by noncomm_ring
    _ = 1 := by rw [hU,mul_one,hV]

theorem gauge_derivative_algebra (k dk B g c : Mat2)
    (hk : k.conjTranspose*k=1) :
    (dk*g+k*(-B*g))*c =
      -(k*B*k.conjTranspose-dk*k.conjTranspose)*(k*g*c) := by
  have hkg (x : Mat2) : k.conjTranspose*(k*x)=x := by rw [←Matrix.mul_assoc,hk,one_mul]
  simp [sub_mul,Matrix.mul_assoc,hkg,neg_mul,mul_neg]
  noncomm_ring

end KWA4LoopMatrix

