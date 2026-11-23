import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.DenseEmbedding
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace Input2NOrbit1535

theorem orbit_measurable {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (rho : ℝ) (hrho : 0 < rho) (F : ℝ → K)
    (hF : ∀ w : K, ContinuousOn (fun R => ⟪w, F R⟫_ℂ) (Set.Ioo 0 rho)) :
    AEStronglyMeasurable F (volume.restrict (Set.Ioo 0 rho)) := by
  classical
  let I := Set.Ioo (0 : ℝ) rho
  haveI : Nonempty I := ⟨⟨rho / 2, by dsimp [I]; constructor <;> linarith⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq I
  let d : ℕ → K := fun n => F (q n)
  let U : ℕ → Submodule ℂ K := fun n => Submodule.span ℂ (d '' Set.Iic n)
  have hfin : ∀ n, FiniteDimensional ℂ (U n) := fun n =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_Iic n).image d)
  have hcomp : ∀ n, CompleteSpace (U n) := fun n => FiniteDimensional.complete ℂ (U n)
  have hmono : Monotone U := fun m n hmn =>
    Submodule.span_mono (Set.image_subset _ (Set.Iic_subset_Iic.mpr hmn))
  let S := (⨆ n, U n).topologicalClosure
  have hd : ∀ n, d n ∈ (⨆ n, U n) := fun n =>
    Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨n, Set.right_mem_Iic, rfl⟩)
  have hmem : ∀ R ∈ I, F R ∈ S := by
    intro R hR
    rw [show S = (⨆ n, U n).topologicalClosure from rfl,
      ← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal _ _).2
    intro w hw
    have hz : ∀ n, ⟪w, F (q n)⟫_ℂ = 0 := fun n =>
      (Submodule.mem_orthogonal' _ _).1 hw (d n) (hd n)
    have hc : Continuous (fun r : I => ⟪w, F r⟫_ℂ) :=
      (hF w).comp_continuous continuous_subtype_val (fun r => r.property)
    have he : (fun r : I => ⟪w, F r⟫_ℂ) = fun _ => 0 :=
      hq.equalizer hc continuous_const (funext hz)
    exact congrFun he ⟨R, hR⟩
  have hlim : ∀ R ∈ I,
      Filter.Tendsto (fun n => ((U n).orthogonalProjection (F R) : K))
        Filter.atTop (nhds (F R)) := by
    intro R hR
    have hp := Submodule.orthogonalProjection_tendsto_closure_iSup U hmono (F R)
    have he : (S.orthogonalProjection (F R) : K) = F R := by
      exact congrArg Subtype.val (S.orthogonalProjection_mem_subspace_eq_self ⟨F R, hmem R hR⟩)
    change Filter.Tendsto (fun n => ((U n).orthogonalProjection (F R) : K))
      Filter.atTop (nhds (S.orthogonalProjection (F R) : K)) at hp
    rw [he] at hp
    exact hp
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun n R => ((U n).orthogonalProjection (F R) : K)) ?_ ?_
  · intro n
    have heq : (fun R => ((U n).orthogonalProjection (F R) : K)) = fun R =>
        ∑ i, ⟪((stdOrthonormalBasis ℂ (U n)) i : K), F R⟫_ℂ •
          ((stdOrthonormalBasis ℂ (U n)) i : K) := by
      funext R
      rw [(stdOrthonormalBasis ℂ (U n)).orthogonalProjection_eq_sum (F R)]
      push_cast
      rfl
    change AEStronglyMeasurable (fun R => ((U n).orthogonalProjection (F R) : K)) _
    rw [heq]
    exact Finset.aestronglyMeasurable_sum _ fun i _ =>
      ((hF ((stdOrthonormalBasis ℂ (U n)) i : K)).aestronglyMeasurable
        measurableSet_Ioo).smul_const _
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with R hR
    exact hlim R hR

end Input2NOrbit1535
