import ActualLocalC1RepresentativeSourceAE
import FirstDerivativeAssemblyActual

noncomputable section
set_option autoImplicit false
namespace KWActualLocalC1Representative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWLocalizedWeakSource KWWeakClifford KWActualPotentialIdentification KWFirstDerivativeAssembly
open MeasureTheory Set Filter
open scoped ContDiff

theorem rowPotential_C1_of_source_holder (chi : Point → ℝ) (B v : Correction)
    (hc : ∀a : Fin 8, ∀k : Fin 3, Continuous (fun x => localizedSource chi B v x (a,k)))
    (hs : ∀a : Fin 8, ∀k : Fin 3, HasCompactSupport (fun x => localizedSource chi B v x (a,k)))
    (hh : ∀a : Fin 8, ∀k : Fin 3, ∃M : ℝ, 0≤M ∧ ∀x y,
      |localizedSource chi B v x (a,k)-localizedSource chi B v y (a,k)|≤M*‖x-y‖^(1/2:ℝ))
    (r : Fin 8) (k : Fin 3) : ContDiff ℝ 1 (rowPotential chi B v 0 r k) := by
  apply ContDiff.sum
  intro a _
  obtain ⟨M,hM,hbound⟩ := hh a k
  exact compact_holder_potential_C1 (1/2) M (by norm_num) (by norm_num) hM
    _ (hc a k) (hs a k) hbound r a

theorem potentialRepresentative_C1_of_source_holder (chi : Point → ℝ) (B v : Correction)
    (hc : ∀a : Fin 8, ∀k : Fin 3, Continuous (fun x => localizedSource chi B v x (a,k)))
    (hs : ∀a : Fin 8, ∀k : Fin 3, HasCompactSupport (fun x => localizedSource chi B v x (a,k)))
    (hh : ∀a : Fin 8, ∀k : Fin 3, ∃M : ℝ, 0≤M ∧ ∀x y,
      |localizedSource chi B v x (a,k)-localizedSource chi B v y (a,k)|≤M*‖x-y‖^(1/2:ℝ)) :
    ContDiff ℝ 1 (correctionValue (potentialRepresentative chi B v)) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (rowPotential_C1_of_source_holder chi B v hc hs hh (Fin.castAdd 4 i) k).div_const _
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (rowPotential_C1_of_source_holder chi B v hc hs hh (Fin.natAdd 4 i) k).div_const _

theorem potentialRepresentative_C1_of_vector_source_holder
    (chi : Point → ℝ) (hchi : scalarTest chi) (B v : Correction)
    (hc : Continuous (localizedSource chi B v))
    (M : ℝ) (hM : 0≤M)
    (hh : ∀x y, ‖localizedSource chi B v x-localizedSource chi B v y‖≤M*‖x-y‖^(1/2:ℝ)) :
    ContDiff ℝ 1 (correctionValue (potentialRepresentative chi B v)) := by
  apply potentialRepresentative_C1_of_source_holder chi B v
  · intro a k
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℝ) (a,k)).continuous.comp hc
  · intro a k
    apply (localizedSource_compact chi hchi B v).mono
    intro x hx hz
    exact hx (by simp [hz])
  · intro a k
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℝ) (a,k)
    refine ⟨‖L‖*M, mul_nonneg (norm_nonneg _) hM, ?_⟩
    intro x y
    change |L (localizedSource chi B v x)-L (localizedSource chi B v y)|≤_
    rw [←map_sub,←Real.norm_eq_abs]
    calc
      _≤‖L‖*‖localizedSource chi B v x-localizedSource chi B v y‖ := L.le_opNorm _
      _≤‖L‖*(M*‖x-y‖^(1/2:ℝ)) := mul_le_mul_of_nonneg_left (hh x y) (norm_nonneg _)
      _=_ := by ring

end KWActualLocalC1Representative
