import Input3AllPeriodAdjoint
import Input3AllPeriodJump
import Input3SourceProduct

open Set GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

/-- The homogeneous propagation matrix uses the two branches with a common source. -/
def propagator (k : ℕ) (n : Lattice) (y t : ℝ) : M24 := branch true k n y t - branch false k n y t

theorem propagator_id (k : ℕ) (n : Lattice) {y : ℝ} (hy : 0<y) : propagator k n y y=1 := jump k n y hy

theorem propagator_fwd (k : ℕ) (n : Lattice) {y : ℝ} (hy : 0<y) (s : ℝ) (i j : Fin 24) :
    HasDerivAt (fun t => propagator k n t s i j) ((generator k n y*propagator k n y s) i j) y := by
  simpa only [propagator,mul_sub,Matrix.sub_apply] using (branch_deriv true k n hy s i j).sub (branch_deriv false k n hy s i j)

theorem propagator_adj (k : ℕ) (n : Lattice) (y : ℝ) {s : ℝ} (hs : 0<s) (i j : Fin 24) :
    HasDerivAt (fun t => propagator k n y t i j) (-((propagator k n y s*generator k n s) i j)) s := by
  simpa only [propagator,sub_mul,Matrix.sub_apply,neg_sub_neg,neg_sub] using
    (source_deriv true k n y hs i j).sub (source_deriv false k n y hs i j)

theorem branch_factor (b : Bool) (k : ℕ) (n : Lattice) {y r : ℝ} (hy : 0<y) (hr : 0<r) (s : ℝ) :
    propagator k n y r * branch b k n r s = branch b k n y s := by
  ext i j
  let K := propagator k n y
  let w := fun t l => branch b k n t s l j
  let f := fun t => (K t).mulVec (w t) i
  have hd (t : ℝ) (ht : 0<t) : HasDerivAt f 0 t := by
    have hw (l : Fin 24) : HasDerivAt (fun z => w z l) ((generator k n t).mulVec (w t) l) t := branch_deriv b k n ht s l j
    have h := Input3SourceHeight.mulVec_product K (generator k n t) (propagator_adj k n y ht) w _ hw i
    simpa only [sub_self,Matrix.mulVec_zero,Pi.zero_apply] using h
  obtain ⟨z,hz⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t (ht : t ∈ Ioi (0:ℝ)) => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
  have he : f r=f y := (hz r hr).trans (hz y hy).symm
  change (propagator k n y r * branch b k n r s) i j = (propagator k n y y * branch b k n y s) i j at he
  simpa only [propagator_id k n hy,one_mul] using he

end Input3AllPeriod
