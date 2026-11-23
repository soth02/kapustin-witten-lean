import Input3ZeroModeMass
import Input3SourceCutoffs

open KWTargetPerturbation GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
open MWLitSpectralMassBounds155 MWLitFibreSpectralProjectors149 Input3SourceCutoffs
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalMass

theorem projector_coordinates (a : ℤ) (v : KWFmu370.St) : complexFlat (E149 a v) = Ec a *ᵥ complexFlat v := by
  funext k
  unfold complexFlat
  rw [E149_flat]
  exact Complex.ofRealHom.map_mulVec (MWLitSpModeContract784.cast24 (P149 a)) _ k

theorem flat_add (u v : KWFmu370.St) : complexFlat (u+v) = complexFlat u + complexFlat v := by
  funext k; simp [complexFlat]

theorem flat_smul (r : ℝ) (v : KWFmu370.St) : complexFlat (r • v) = r • complexFlat v := by
  funext k; simp [complexFlat,Complex.real_smul]

theorem combine (a b c d : ℝ) (v : KWFmu370.St) :
    complexFlat (comb E149 a b c d v) = (comb Ec a b c d) *ᵥ complexFlat v := by
  simp only [comb,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,flat_add,flat_smul,
    projector_coordinates,Matrix.add_mulVec,Matrix.smul_mulVec_assoc]

theorem coordinates (i : Fin 5) (p : Point) (v : KWFmu370.St) :
    complexFlat (mass i p v) = massRow Ec i (p 3) *ᵥ complexFlat v := by
  unfold mass
  by_cases hz : i = 0
  · subst i; simp only [massRow_zero,combine]
  by_cases hn : i = 4
  · subst i; simp only [massRow_four,combine]
  · simp only [massRow_other _ _ _ hz hn,combine]

/-- In original 920 coordinates, integration of the true normalized zero mode plus
the physical normal contact gives exactly the prescribed mass operator on every vector. -/
theorem physical_mass (i : Fin 5) (p : Point) (hp : p ∈ KWMW272.Slab) (v : KWFmu370.St) :
    complexFlat (mass i p v) = ((if i = 4 then (1:M24) else 0) +
      ∫ s in (0:ℝ)..4, s⁻¹ • coeff i (p 3) s 0) *ᵥ complexFlat v := by
  rw [(all_mass i hp.1 hp.2).2,coordinates]

end Input3PhysicalMass
