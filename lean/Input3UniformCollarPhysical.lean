import Input3UniformCollarSums
import Input3SourceDomination
open scoped BigOperators
open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarPhysical

/-- A spatial bound for the full physical row, including all modes and the corrected source. -/
theorem bound :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p q : Point), p ∈ KWMW272.Slab → q ∈ KWMW272.Slab →
      (2*q 3≤p 3 ∨ 2*p 3≤q 3) →
      ‖Input3PhysicalKernel.physical i p q‖ ≤
        C*(min (p 3) (q 3)/max (p 3) (q 3))*((max (p 3) (q 3))⁻¹)^3 := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarSums.row_mass
  refine ⟨576*C,by positivity,?_⟩
  intro i p q hp hq hor
  have hn : p 3 ≠ q 3 := by rcases hor with h|h <;> linarith [hp.1,hq.1]
  have hg : Input3PhysicalKernel.Guard p q := ⟨hp,hq,(Input3PhysicalKernel.guard_iff _ _).2 (Or.inr hn)⟩
  let r := Input3PhysicalKernel.disp p q
  let B := C*(min (p 3) (q 3)/max (p 3) (q 3))*((max (p 3) (q 3))⁻¹)^3
  have hB : 0 ≤ B := by dsimp [B]; have := hp.1; have := hq.1; positivity
  obtain ⟨hsum,hmain⟩ := H i (p 3) (q 3) hp.1 hp.2.le hq.1 hq.2.le hor
  have he (k l : Fin 24) : ‖Input3PhysicalKernel.realRow i r (p 3) (q 3) k l‖ ≤ B := by
    have hs := Input3SeparatedKernel.entry_series i hp.1 hp.2 hq.1 hq.2 hn k l r
    let f := fun n => (1/216:ℂ)*(ephase r n*Input3SeparatedKernel.coeff i (p 3) (q 3) n k l)
    have hdom n : ‖f n‖ ≤ N (Input3SeparatedKernel.coeff i (p 3) (q 3) n) := by
      dsimp [f]; rw [norm_mul,norm_mul,Input3SeparatedKernel.phase_norm,one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (Input3UniformModes.entry_le _ k l)
    have sf := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hdom hsum
    change |(Input3SeparatedKernel.kernel i (p 3) (q 3) r k l).re| ≤ _
    rw [←hs.tsum_eq]
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm sf).trans
      ((sf.tsum_le_tsum hdom hsum).trans hmain))
  have hab : 576*C*(min (p 3) (q 3)/max (p 3) (q 3))*((max (p 3) (q 3))⁻¹)^3 = 576*B := by
    dsimp [B]; ring
  rw [hab]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [← KWXprimeU0.norm_flat (Input3PhysicalKernel.physical i p q u),Input3PhysicalKernel.flat_action _ _ _ hg]
  refine (Input3SourceBand.flat_bound _ _ (fun _ _ => B) he (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq ?_
  simp
  ring

end Input3UniformCollarPhysical
