import Input3ComparableSymbol
import Input3AxisScaling
import GmLatticeGuard244
open GmOffDiagSym159 GmOffDiagOverlap159 GmActualSegment224 Input3SeparatedKernel Input3ComparableSymbol
set_option autoImplicit false
noncomputable section
namespace Input3ComparableLattice

noncomputable def freq (n : Lattice) (j : Fin 3) (t : ℝ) := shift (xi n) j ((Real.pi/3)*t)
noncomputable def curve (i : Fin 5) (y s : ℝ) (n : Lattice) (j : Fin 3) (t : ℝ) :=
  symbol i y s (freq n j t)

theorem sample (i : Fin 5) (y s : ℝ) (n : Lattice) (j : Fin 3) (k : ℕ) (hn : n+k • ej j≠0) :
    curve i y s n j k=coeff i y s (n+k • ej j) := by
  have hh : freq n j k=xi (n+k • ej j) := by
    simpa only [freq,shift,mul_comm (Real.pi/3) (k:ℝ)] using GmLatticeGuard244.xi_shift244 n j k
  rw [curve,hh]; exact Input3ComparableSymbol.sample _ _ _ _ hn

theorem jets : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    max y s≤2*min y s → ∀ (n : Lattice) (j : Fin 3) (t : ℝ),
    let r := radius (freq n j t)
    1≤r → 1≤max y s*r → ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun u => curve i y s n j u p q) t ∧
      ∀ m : ℕ, m≤6 → ‖iteratedDeriv m (fun u => curve i y s n j u p q) t‖ ≤
          C*factor i (max y s) r*(r⁻¹)^m*Real.exp (-(|y-s| *r)/2) := by
  obtain ⟨A,hA,H⟩ := axis
  let h := Real.pi/3
  have hh : 1≤h := by dsimp only [h]; linarith [Real.pi_gt_three]
  have hh0 : 0<h := by linarith
  refine ⟨h^6*A,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hcomp n j t r hr hscale p q
  let f := fun v => symbol i y s (shift (xi n) j v) p q
  have hd := H i y s hy hy4 hs hs4 hcomp (xi n) j (h*t) hr hscale p q
  change ContDiffAt ℝ 6 f (h*t) ∧ _ at hd
  change ContDiffAt ℝ 6 (fun u => f (h*u)) t ∧ ∀ m : ℕ, m≤6 → ‖iteratedDeriv m (fun u => f (h*u)) t‖≤_
  refine ⟨hd.1.comp t (contDiffAt_const.mul contDiffAt_id),?_⟩
  intro m hm
  rw [Input3AxisScaling.local_scale f h m hm t hd.1,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hh0.le m)]
  have hb := mul_le_mul (pow_le_pow_right₀ hh hm) (hd.2 m hm) (norm_nonneg _) (pow_nonneg hh0.le 6)
  refine hb.trans_eq ?_
  change h^6*(A*factor i (max y s) r*(r⁻¹)^m*Real.exp (-(|y-s| *r)/2))=_
  ring

end Input3ComparableLattice
