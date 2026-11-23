import Input3FiniteSourceAction
import Mathlib.MeasureTheory.Integral.Prod

open KWTargetPerturbation MeasureTheory Set CubeOrthogonality1160
open Input3SourceModes Input3PhysicalKernel Input3SeparatedKernel
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3FiniteSourceAction

def actualCoefficient (h : Point → KWFmu370.St) (n : Lattice) (l : Fin 24) (s : ℝ) : ℂ :=
  (1/216 : ℂ) * ∫ z in Q 3, conj (phase 3 n z) * coord l (h (pt z s))

theorem recover (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ) (h : Point → KWFmu370.St)
    {n : Lattice} (hn : n ∈ S) (l : Fin 24)
    (hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
      ∀ k, coord k (h (pt z s)) = ∑ m ∈ S, c m s k * phase 3 m z) :
    actualCoefficient h n l =ᵐ[volume.restrict (Ioo (0:ℝ) 4)] (fun s => c n s l) := by
  filter_upwards [hfin] with s hs
  rw [← cube_eq_Dcell] at hs
  let g (m : Lattice) (z : Tangent) := c m s l * (conj (phase 3 n z) * phase 3 m z)
  have he : (fun z => conj (phase 3 n z) * coord l (h (pt z s))) =ᵐ[volume.restrict (Q 3)]
      (fun z => ∑ m ∈ S, g m z) := by
    filter_upwards [hs] with z hz
    rw [hz l,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by dsimp [g]; ring)
  have hi (m : Lattice) : IntegrableOn (g m) (Q 3) := integrableOn_Q_of_continuous 3
    (continuous_const.mul (((continuous_star.comp (continuous_phase 3 n)).mul (continuous_phase 3 m))))
  have hm (m : Lattice) : (∫ z in Q 3, g m z) = if n=m then 216*c m s l else 0 := by
    rw [show (∫ z in Q 3, g m z) = c m s l * ∫ z in Q 3, conj (phase 3 n z) * phase 3 m z by
      exact integral_const_mul ..,integral_conj_phase_mul_phase 3 (by norm_num)]
    by_cases hnm : n=m
    · simp [hnm]; ring
    · simp [hnm]
  unfold actualCoefficient
  rw [integral_congr_ae he,integral_finset_sum S (fun m _ => hi m)]
  simp_rw [hm]
  simp [hn]

theorem coefficient_bounded (h : Point → KWFmu370.St) {C : ℝ} (hR : KWFprime255.RhoBound C h) (n : Lattice) (l : Fin 24) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioo (0:ℝ) 4, ‖actualCoefficient h n l s‖ ≤ B := by
  let B := max C 0
  have hB : 0 ≤ B := le_max_right .. 
  refine ⟨‖(1/216:ℂ)‖*((‖coord l‖*B)*volume.real (Q 3)),by positivity,?_⟩
  intro s hs
  rw [actualCoefficient,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_setIntegral_le_of_norm_le_const Input3SmoothPeriodicTests.finite_cube
  intro z hz
  have hp : pt z s ∈ KWMW268.Q0box 0 := by
    refine ⟨fun j => ?_,?_⟩
    · simpa [KWMW268.a,pt,Fin.snoc_castSucc] using hz j
    · simpa [pt_height] using hs
  rw [norm_mul,Complex.norm_conj,Input3SmoothPeriodicTests.phase_norm,one_mul]
  exact ((coord l).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hR.1 _ hp).trans (le_max_left ..)) (norm_nonneg _))

theorem coefficient_measurable (h : Point → KWFmu370.St) (hc : ContinuousOn h KWMW272.Slab) (n : Lattice) (l : Fin 24) :
    AEStronglyMeasurable (actualCoefficient h n l) (volume.restrict (Ioo (0:ℝ) 4)) := by
  let A : Set (ℝ × Tangent) := Ioo (0:ℝ) 4 ×ˢ univ
  let f : ℝ × Tangent → ℂ := fun z => conj (phase 3 n z.2) * coord l (h (pt z.2 z.1))
  have hmA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hf : ContinuousOn f A := ((continuous_star.comp ((continuous_phase 3 n).comp continuous_snd)).continuousOn).mul
    ((coord l).continuous.comp_continuousOn (hc.comp Input3SourceBand.continuous_pt.continuousOn
      (fun z hz => (pt_slab _ _).2 hz.1)))
  have hmeas : StronglyMeasurable (A.indicator f) := by
    classical
    have E : A.indicator f = A.piecewise f (fun _ => (0:ℂ)) := by
      funext z; by_cases hz : z ∈ A <;> simp [hz,Set.piecewise]
    rw [E]
    exact (hf.measurable_piecewise (continuousOn_const (c := (0:ℂ))) hmA).stronglyMeasurable
  have he : actualCoefficient h n l =ᵐ[volume.restrict (Ioo (0:ℝ) 4)]
      (fun s => (1/216:ℂ) * ∫ z in Q 3, A.indicator f (s,z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hA (z : Tangent) : (s,z) ∈ A := ⟨hs,mem_univ _⟩
    simp only [actualCoefficient,indicator_of_mem (hA _),f]
  exact (stronglyMeasurable_const.mul (hmeas.integral_prod_right' (ν := volume.restrict (Q 3)))).aestronglyMeasurable.congr he.symm

end Input3FiniteSourceAction
