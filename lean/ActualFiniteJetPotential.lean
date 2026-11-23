import KernelFiniteJetGain
import FiniteHolderJetsComponents
import ActualLocalC1RepresentativePotential

noncomputable section
set_option autoImplicit false
namespace KWActualFiniteJetPotential
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWLocalizedWeakSource
open KWWeakClifford KWActualPotentialIdentification KWKernelFiniteJetGain KWFiniteHolderJets
open KWDiracKernel MeasureTheory
open scoped ContDiff

theorem rowPotential_finite_jet_gain (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha<1)
    (n : ℕ) (chi : Point → ℝ) (hchi : scalarTest chi) (B v : Correction)
    (hs : FiniteHolderJets alpha n (localizedSource chi B v)) (r : Fin 8) (k : Fin 3) :
    FiniteHolderJets (alpha/2) (n+1) (rowPotential chi B v 0 r k) := by
  apply jets_sum (n+1) Finset.univ
  intro a _
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℝ) (a,k)
  have hcomp : HasCompactSupport (fun x => localizedSource chi B v x (a,k)) := by
    apply (localizedSource_compact chi hchi B v).mono
    intro x hx hz
    exact hx (by simp [hz])
  exact compact_potential_finite_jet_gain alpha ha ha1 r a n _ hcomp (jets_clm n L hs)

/-- The gain applies to all connection/Higgs and Lie slots, with the
actual nonzero mass normalization unchanged. -/
theorem potentialRepresentative_finite_jet_gain (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha<1)
    (n : ℕ) (chi : Point → ℝ) (hchi : scalarTest chi) (B v : Correction)
    (hs : FiniteHolderJets alpha n (localizedSource chi B v)) :
    FiniteHolderJets (alpha/2) (n+1) (correctionValue (potentialRepresentative chi B v)) := by
  have hrow (r : Fin 8) (k : Fin 3) :
      FiniteHolderJets (alpha/2) (n+1) (fun x => rowPotential chi B v 0 r k x/kernelMass) := by
    simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      jets_smul (n+1) (jets_const (alpha/2) (n+1) (kernelMass⁻¹))
        (rowPotential_finite_jet_gain alpha ha ha1 n chi hchi B v hs r k)
  exact jets_prod (n+1)
    (jets_pi (n+1) _ (fun i => jets_pi (n+1) _ (fun k => hrow (Fin.castAdd 4 i) k)))
    (jets_pi (n+1) _ (fun i => jets_pi (n+1) _ (fun k => hrow (Fin.natAdd 4 i) k)))

end KWActualFiniteJetPotential
