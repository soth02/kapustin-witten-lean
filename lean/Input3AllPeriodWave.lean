import Input3AllPeriodModes
import Nonvac268

open KWTargetPerturbation KWMW268 CubeOrthogonality1160 GmOffDiagSym159 Input3SeparatedKernel
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

abbrev Space := Fin 3 → ℝ
def joined (k : ℕ) (n : Lattice) (y s : ℝ) : M24 :=
  if s≤y then branch true k n y s else branch false k n y s

theorem joined_deriv (k : ℕ) (n : Lattice) {y s : ℝ} (hy : 0<y) (hys : y≠s) (i j : Fin 24) :
    HasDerivAt (fun t => joined k n t s i j) ((generator k n y * joined k n y s) i j) y := by
  rcases lt_or_gt_of_ne hys with h | h
  · rw [joined,if_neg (not_le.mpr h)]
    apply (branch_deriv false k n hy s i j).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht using by simp [joined,not_le.mpr ht]
  · rw [joined,if_pos h.le]
    apply (branch_deriv true k n hy s i j).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht using by simp [joined,ht.le]

def wave (k : ℕ) (n : Lattice) (x : Space) (y s : ℝ) : M24 := phase (a k) n x • joined k n y s

theorem phase_line (k : ℕ) (n : Lattice) (x : Space) (j : Fin 3) (t : ℝ) :
    phase (a k) n (x+Pi.single j t)=phase (a k) n x * Complex.exp ((Complex.I*(frequency k n j:ℂ))*(t:ℂ)) := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
  congr 1
  have e : ∑ i : Fin 3, ((Real.pi*(n i:ℝ)/a k:ℝ):ℂ)*((((Pi.single j t : Space) i):ℝ):ℂ) =
      (frequency k n j:ℂ)*(t:ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same,frequency]
    · intro i _ hi;simp [Pi.single_eq_of_ne hi]
    · simp
  rw [e];ring

theorem phase_deriv (k : ℕ) (n : Lattice) (x : Space) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => phase (a k) n (x+Pi.single j t)) ((Complex.I*(frequency k n j:ℂ))*phase (a k) n x) 0 := by
  let z := Complex.I*(frequency k n j:ℂ)
  have h : HasDerivAt (fun t : ℝ => z*(t:ℂ)) z 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul z)
  have he := (h.cexp).const_mul (phase (a k) n x)
  simpa only [phase_line,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,z,mul_comm (phase (a k) n x)] using he

theorem horiz_deriv (k : ℕ) (n : Lattice) (x : Space) (y s : ℝ) (j : Fin 3) (u v : Fin 24) :
    HasDerivAt (fun t : ℝ => wave k n (x+Pi.single j t) y s u v)
      (((Complex.I*(frequency k n j:ℂ)) • wave k n x y s) u v) 0 := by
  exact ((phase_deriv k n x j).mul_const (joined k n y s u v)).congr_deriv (by
    simp only [wave,Matrix.smul_apply,smul_eq_mul];ring)

theorem vert_deriv (k : ℕ) (n : Lattice) (x : Space) {y s : ℝ} (hy : 0<y) (hys : y≠s) (u v : Fin 24) :
    HasDerivAt (fun t => wave k n x t s u v) ((generator k n y * wave k n x y s) u v) y := by
  simpa only [wave,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul] using
    (joined_deriv k n hy hys u v).const_mul (phase (a k) n x)

theorem normalized_pde (k : ℕ) (n : Lattice) (x : Space) {y s : ℝ} (hy : 0<y) (hys : y≠s) :
    (show M24 from fun u v => deriv (fun t => wave k n x t s u v) y) +
      (∑ j : Fin 3,Jc j * (show M24 from fun u v => deriv (fun t : ℝ => wave k n (x+Pi.single j t) y s u v) 0)) =
      (((y⁻¹ : ℝ):ℂ) • Ac) * wave k n x y s := by
  have hv : (fun u v => deriv (fun t => wave k n x t s u v) y) = generator k n y * wave k n x y s :=
    funext fun u => funext fun v => (vert_deriv k n x hy hys u v).deriv
  have hh (j : Fin 3) : (fun u v => deriv (fun t : ℝ => wave k n (x+Pi.single j t) y s u v) 0) =
      (Complex.I*(frequency k n j:ℂ)) • wave k n x y s := funext fun u => funext fun v => (horiz_deriv ..).deriv
  rw [hv]
  simp only [hh,Matrix.mul_smul,generator,add_mul,symbol,Matrix.smul_mul,Finset.sum_mul,
    Finset.smul_sum,smul_smul,neg_mul,neg_smul,Finset.sum_neg_distrib]
  abel

def torusState (k : ℕ) (n : Lattice) (s : ℝ) (v : Fin 24) : MState k := fun m =>
  if (m.2:ℝ)∈Set.Ioo 0 4 then KWXprimeU0.flat.symm (fun u =>
    (wave k n (fun j => chart k m j.castSucc) m.2 s u v).re) else 0

theorem state_chart (k : ℕ) (n : Lattice) (s : ℝ) (v : Fin 24) (p : Point) (hp : p∈Q0box k) :
    KWXprimeU0.flat (T268 k (torusState k n s v) p) =
      fun u => (wave k n (fun j => p j.castSucc) (p 3) s u v).re := by
  classical
  change KWXprimeU0.flat (if h : p∈Q0box k then torusState k n s v (proj k p (Q0box_y h)) else 0)=_
  rw [dif_pos hp]
  simp only [torusState,show ((proj k p (Q0box_y hp)).2:ℝ)=p 3 from rfl,
    if_pos (show p 3∈Set.Ioo 0 4 from hp.2),KWMW268N.chart_proj k hp,LinearEquiv.apply_symm_apply]

end Input3AllPeriod
