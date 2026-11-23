import Input3NearActionNorm
import Input3FarActionNorm
import Input3OriginalFiniteInverse

open Set KWTargetPerturbation KWFprime255 Input3ImageData Input3SourceCutoffs MWLitLprimeCLM775
open MWLitSmoothCutoffAdmissibility1197 MWLitCpackElaboration1201 MWLitL8CshellLeanTwin1192
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem bdd_add {F G : Point → KWFmu370.St} (hf : ChartBdd F) (hg : ChartBdd G) : ChartBdd (F+G) :=
  bdd_of_rho (add_nonneg (bounds hf).1 (bounds hg).1) (rho_add (bounds hf).2 (bounds hg).2)

/-- The literal G3 norm estimate for the physical corrected kernel and mass follows
from the concrete N1, N2 and F1 tests at their original quantifiers. -/
theorem c5_of_tests {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A C B : ℝ}
    (h1 : NearEstimates ζ A) (h2 : NearCancellation ζ C) (h3 : FarMoments ζ B)
    (H : Point → KWFmu370.St) (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) (i : Fin 5) :
    ChartBdd (action i H) ∧ NN (action i H) ≤ (16768*A+8*C+78*B+86*Sspec)*NN H := by
  let M := fun p => mass i p (H p)
  let N := part (near ζ i) H
  let F := part (far ζ i) H
  have he : EqOn (action i H) (M+N+F) (KWMW268.Q0box 0) :=
    fun _ hp => (split_integrable hζ i H hc hP hb hp).2.2
  obtain ⟨hm,hm'⟩ := mass_norm i H hb
  obtain ⟨hn,hn'⟩ := near_norm hζ h1 h2 i hc hP hb
  obtain ⟨hf,hf'⟩ := far_norm hζ h3 i H hc hP hb
  have hmn : ChartBdd (M+N) := bdd_add hm hn
  have hsum : ChartBdd (M+N+F) := bdd_add hmn hf
  have htrue := KWXprimeU1.RhoBound_congr he.symm (bounds hsum).2
  refine ⟨bdd_of_rho (bounds hsum).1 htrue,?_⟩
  rw [NN_congr he]
  apply (KWXprimeNorm295.NN_add_le hmn hf).trans
  apply (add_le_add (KWXprimeNorm295.NN_add_le hm hn) hf').trans
  apply (add_le_add_right (add_le_add hm' hn') _).trans
  have hS : 0 ≤ Sspec := MWLitSpectralMassBounds155.sspecOf_nonneg _
  nlinarith [mul_nonneg hS (bounds hb).1]

/-- Fixed before the finite Fourier support and with the actual Xprime and Fprime projectors
constructed, the three kernel estimates suffice for the stated 775 L8 interface. -/
theorem l8_of_tests {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A C B : ℝ}
    (h1 : NearEstimates ζ A) (h2 : NearCancellation ζ C) (h3 : FarMoments ζ B) :
    L8PropShell1192 (5*‖Cpack1201‖*(16768*A+8*C+78*B+86*Sspec)) := by
  apply Input3OriginalFiniteInverse.l8_of_c5
  · have hS : 0 ≤ Sspec := MWLitSpectralMassBounds155.sspecOf_nonneg _
    linarith [h1.1,h2.1,h3.1]
  · exact fun H hc hp hb i => (c5_of_tests hζ h1 h2 h3 H hc hp hb i).2

end Input3Shell
