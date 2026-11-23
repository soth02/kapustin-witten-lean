import Input3SlopeFreqOperator
import Input3PhysicalPDE
import Input3PhysicalSlope

open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
open Input3PhysicalKernel Input3Shell GmAffineEntrySumNorm1301
open Filter Set
open scoped Topology BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

private theorem phase_derivative (n : Lattice) (r : Tangent) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ephase (r+Pi.single j u) n)
      (ephase (r+Pi.single j t) n * xiFactor j n) t := by
  have dot (u : ℝ) : (∑ a : Fin 3, (n a : ℝ)*(r+Pi.single j u : Tangent) a) =
      (∑ a : Fin 3, (n a : ℝ)*r a)+(n j : ℝ)*u := by
    simp [Pi.add_apply,mul_add,Finset.sum_add_distrib,Pi.single_apply,mul_ite]
  simp only [ephase,dot]
  have h := (((hasDerivAt_id t).const_mul (n j : ℝ)).const_add
    (∑ a : Fin 3, (n a : ℝ)*r a)).const_mul (Real.pi/3)
  simpa [xiFactor,xi,mul_comm,mul_left_comm,mul_assoc] using (h.ofReal_comp.mul_const Complex.I).cexp

private theorem phase_line (n : Lattice) (r : Tangent) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ephase (Input3TangentialDerivative.line r j u) n)
      (ephase (Input3TangentialDerivative.line r j t) n * xiFactor j n) t :=
  phase_derivative n r j t

private theorem line_zero (r : Tangent) (j : Fin 3) : Input3TangentialDerivative.line r j 0 = r := by
  simp [Input3TangentialDerivative.line]

section
attribute [local irreducible] Input3TangentialDerivative.line Input3SeparatedKernel.kernel Input3SeparatedKernel.coeff ephase

private theorem sum_derivative (a b : Lattice → ℝ → ℂ) (F : ℝ → ℂ) (D : ℂ) (w : Lattice → ℝ)
    (hw : Summable w) (hd : ∀ n t, HasDerivAt (a n) (b n t) t)
    (hb : ∀ n t, ‖b n t‖ ≤ w n) (hA : ∀ t, HasSum (fun n => a n t) (F t))
    (hB : HasSum (fun n => b n 0) D) : HasDerivAt F D 0 := by
  have h := hasDerivAt_tsum (g:=a) (g':=b) (y₀:=0) hw hd hb (hA 0).summable 0
  have e : (fun t => ∑' n, a n t) = F := funext fun t => (hA t).tsum_eq
  rwa [e,hB.tsum_eq] at h


private theorem horizontal_general (A : Lattice → ℂ) (F : Tangent → ℂ) (r : Tangent) (j : Fin 3)
    (D : ℂ) (w : Lattice → ℝ) (hw : Summable w)
    (hA : ∀ R, HasSum (fun n => (1/216:ℂ)*(ephase R n*A n)) (F R))
    (hD : HasSum (fun n => (1/216:ℂ)*(ephase r n*(xiFactor j n*A n))) D)
    (hB : ∀ n : Lattice, ‖(1/216:ℂ)‖*(|xi n j| * ‖A n‖) ≤ w n) :
    HasDerivAt (fun t : ℝ => F (Input3TangentialDerivative.line r j t)) D 0 := by
  let a (n : Lattice) (t : ℝ) := (1/216:ℂ)*(ephase (Input3TangentialDerivative.line r j t) n*A n)
  let b (n : Lattice) (t : ℝ) := (1/216:ℂ)*(ephase (Input3TangentialDerivative.line r j t) n*(xiFactor j n*A n))
  have hd (n : Lattice) (t : ℝ) : HasDerivAt (a n) (b n t) t := by
    simpa only [a,b,mul_assoc] using ((phase_line n r j t).mul_const (A n)).const_mul (1/216 : ℂ)
  have bound (n : Lattice) (t : ℝ) : ‖b n t‖ ≤ w n := by
    simp only [b,norm_mul,phase_norm,one_mul,xi_norm]
    exact hB n

  have terms (t : ℝ) : HasSum (fun n => a n t) (F (Input3TangentialDerivative.line r j t)) := by
    dsimp only [a]
    exact hA (Input3TangentialDerivative.line r j t)

  have hsum : HasSum (fun n => b n 0) D := by
    have hz := line_zero r j
    have eq : (fun n => b n 0) = (fun n => (1/216:ℂ)*(ephase r n*(xiFactor j n*A n))) := by
      funext n
      change (1/216:ℂ)*(ephase (Input3TangentialDerivative.line r j 0) n*(xiFactor j n*A n)) = _
      rw [hz]
    rw [eq]
    exact hD
  exact sum_derivative a b (fun t => F (Input3TangentialDerivative.line r j t)) D w hw hd bound terms hsum

end

theorem horizontal_entry (i : Fin 5) (j : Fin 3) {y s : ℝ} (hy : 0<y) (hy4 : y<4)
    (hs : 0<s) (hs4 : s<4) (hne : y≠s) (r : Tangent) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => Input3SeparatedKernel.kernel i y s (r+Pi.single j t) k l)
      (freqEntry i j y s r k l) 0 := by
  obtain ⟨_,_,hm⟩ := weighted_mass
  exact horizontal_general (fun n => Input3SeparatedKernel.coeff i y s n k l)
    (fun R => Input3SeparatedKernel.kernel i y s R k l) r j (freqEntry i j y s r k l)
    (fun n => |xi n j| * N (Input3SeparatedKernel.coeff i y s n))
    (hm i j y s hy hy4 hs hs4 hne).1 (entry_series i hy hy4 hs hs4 hne k l)
    (freq_sum i j hy hy4 hs hs4 hne r k l) (fun n =>
      (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (Input3UniformModes.entry_le _ k l) (abs_nonneg _)))

theorem physical_horizontal (i : Fin 5) (j : Fin 3) {p q : Point} (hp : p∈KWMW272.Slab)
    (hq : q∈KWMW272.Slab) (hne : p 3≠q 3) :
    HasDerivAt (fun t : ℝ => physical i (p+Pi.single j.castSucc t) q) (freqOp i j p q) 0 := by
  have hg : Guard p q := ⟨hp,hq,(guard_iff _ _).2 (Or.inr hne)⟩
  have hmat : HasDerivAt (fun t : ℝ => realRow i (disp p q+Pi.single j t) (p 3) (q 3))
      (fun k l => (freqEntry i j (p 3) (q 3) (disp p q) k l).re) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    apply hasDerivAt_pi.mpr
    intro l
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (horizontal_entry i j hp.1 hp.2 hq.1 hq.2 hne (disp p q) k l)
  apply (lift_derivative hmat).congr_of_eventuallyEq
  filter_upwards [near_guard p q hg j.castSucc] with t ht
  rw [onGuard _ _ _ ht.1 ht.2.1 ht.2.2,tangential_disp,GmLiftGeom268.height_shift268]

end Input3NearSlope
