import Input3AllPeriodAction
open Set MeasureTheory GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

def frozenAction (k : ℕ) (n : Lattice) (r : ℝ) (g : ℝ→Vec) (y : ℝ) : Vec :=
  (∫ s in (0:ℝ)..y, integrand true k n r g s) + ∫ s in y..4, integrand false k n r g s

theorem integrand_factor (b : Bool) (k : ℕ) (n : Lattice) {y r : ℝ} (hy : 0<y) (hr : 0<r) (g : ℝ→Vec) :
    integrand b k n y g = fun s => matrixAction (propagator k n y r) (integrand b k n r g s) := by
  funext s
  rw [matrixAction_apply,integrand,integrand,Matrix.mulVec_smul,Matrix.mulVec_mulVec,branch_factor b k n hy hr s]

theorem integrable_transfer (b : Bool) (k : ℕ) (n : Lattice) {y r : ℝ} (hy : 0<y) (hr : 0<r) (g : ℝ→Vec) {a d : ℝ}
    (hi : IntervalIntegrable (integrand b k n r g) volume a d) :
    IntervalIntegrable (integrand b k n y g) volume a d := by
  rw [integrand_factor b k n hy hr g]
  let T := matrixAction (propagator k n y r)
  exact ⟨T.integrable_comp hi.1,T.integrable_comp hi.2⟩

theorem action_factor (k : ℕ) (n : Lattice) {y r : ℝ} (hy : 0<y) (hr : 0<r) (g : ℝ→Vec)
    (h1 : IntervalIntegrable (integrand true k n y g) volume 0 y)
    (h2 : IntervalIntegrable (integrand false k n y g) volume y 4) :
    action k n g y = (propagator k n y r).mulVec (frozenAction k n r g y) := by
  let T := matrixAction (propagator k n y r)
  have e1 := T.intervalIntegral_comp_comm (integrable_transfer true k n hr hy g h1)
  have e2 := T.intervalIntegral_comp_comm (integrable_transfer false k n hr hy g h2)
  rw [action,integrand_factor true k n hy hr g,integrand_factor false k n hy hr g]
  exact (congrArg₂ (·+·) e1 e2).trans (T.map_add _ _).symm

theorem frozen_deriv (k : ℕ) (n : Lattice) {y : ℝ} (hy : y∈Ioo (0:ℝ) 4) (g : ℝ→Vec)
    (hc : ContinuousOn g (Ioo 0 4)) (h1 : IntervalIntegrable (integrand true k n y g) volume 0 y)
    (h2 : IntervalIntegrable (integrand false k n y g) volume y 4) :
    HasDerivAt (frozenAction k n y g) (y⁻¹ • g y) y := by
  have ct (b : Bool) := integrand_cont b k n y hc
  have hh (b : Bool) := (ct b).continuousAt (isOpen_Ioo.mem_nhds hy)
  have hM (b : Bool) := ContinuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioo (ct b) y hy
  have df := (intervalIntegral.integral_hasDerivAt_right h1 (hM true) (hh true)).add
    (intervalIntegral.integral_hasDerivAt_left h2 (hM false) (hh false))
  apply df.congr_deriv
  rw [←sub_eq_add_neg,integrand,integrand,←smul_sub,←Matrix.sub_mulVec,jump k n y hy.1,Matrix.one_mulVec]

theorem mulVec_deriv (M : ℝ→M24) (w : ℝ→Vec) (M' : M24) (w' : Vec) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (M' i j) t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun z => (M z).mulVec (w z)) (M'.mulVec (w t)+(M t).mulVec w') t := by
  apply hasDerivAt_pi.mpr;intro i
  have h := HasDerivAt.sum (u:=Finset.univ) (fun j _ => (hM i j).mul (hasDerivAt_pi.mp hw j))
  apply h.congr_deriv
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Finset.sum_add_distrib]

end Input3AllPeriod
