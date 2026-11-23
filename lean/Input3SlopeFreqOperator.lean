import Input3SlopeFourierMass
import Input3PhysicalPDE
import Input3PhysicalSlope

open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
open Input3PhysicalKernel Input3Shell GmAffineEntrySumNorm1301
open Filter Set
open scoped Topology BigOperators Matrix
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

noncomputable def xiFactor (j : Fin 3) (n : Lattice) : ℂ := Complex.I*(xi n j : ℂ)
noncomputable def freqEntry (i : Fin 5) (j : Fin 3) (y s : ℝ) (r : Tangent) (k l : Fin 24) : ℂ :=
  ∑' n : Lattice, (1/216:ℂ)*(ephase r n*(xiFactor j n*Input3SeparatedKernel.coeff i y s n k l))
noncomputable def freqOp (i : Fin 5) (j : Fin 3) (p q : Point) : Op :=
  GmLiftAssy269.liftL269 (fun k l => (freqEntry i j (p 3) (q 3) (disp p q) k l).re)

theorem xi_norm (j : Fin 3) (n : Lattice) : ‖xiFactor j n‖ = |xi n j| := by
  simp [xiFactor,Complex.norm_real,Real.norm_eq_abs]

theorem entry_majorant (i : Fin 5) (j : Fin 3) (y s : ℝ) (r : Tangent) (k l : Fin 24)
    (n : Lattice) :
    ‖(1/216:ℂ)*(ephase r n*(xiFactor j n*Input3SeparatedKernel.coeff i y s n k l))‖ ≤
      |xi n j| * N (Input3SeparatedKernel.coeff i y s n) := by
  rw [norm_mul,norm_mul,norm_mul,phase_norm,one_mul,xi_norm]
  exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (Input3UniformModes.entry_le _ k l) (abs_nonneg _))

theorem freq_sum (i : Fin 5) (j : Fin 3) {y s : ℝ} (hy : 0<y) (hy4 : y<4)
    (hs : 0<s) (hs4 : s<4) (hne : y≠s) (r : Tangent) (k l : Fin 24) :
    HasSum (fun n : Lattice => (1/216:ℂ)*(ephase r n*(xiFactor j n*Input3SeparatedKernel.coeff i y s n k l)))
      (freqEntry i j y s r k l) := by
  obtain ⟨_,_,hm⟩ := weighted_mass
  exact ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (entry_majorant i j y s r k l)
    (hm i j y s hy hy4 hs hs4 hne).1).of_norm).hasSum

theorem lift_bound {M : Matrix (Fin 24) (Fin 24) ℝ} {B : ℝ} (hB : 0≤B)
    (hb : ∀ k l, ‖M k l‖ ≤ B) :
    ‖GmLiftAssy269.liftL269 M‖ ≤ 576*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [←KWXprimeU0.norm_flat (GmLiftAssy269.liftL269 M u)]
  change ‖KWXprimeU0.flat (KWXprimeU0.flat.symm (M *ᵥ (KWXprimeU0.flat u)))‖ ≤ _
  rw [LinearEquiv.apply_symm_apply]
  exact (Input3SourceBand.flat_bound _ _ (fun _ _ => B) hb (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq (by simp;ring)


end Input3NearSlope
