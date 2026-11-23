import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open Classical
open scoped ContDiff
namespace RegularDistribution1545
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev I := Fin 8 × Fin 3
noncomputable def B : Set E := {x | ‖x‖ < 1}
noncomputable def IsTest (ψ : E → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B

-- Operator norms of real multilinear derivatives, including the zeroth.
noncomputable def JetBound (K : Set E) (N : ℕ) (ψ : E → ℂ) (R : ℝ) : Prop :=
  ∀ n ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ n ψ x‖ ≤ R

-- A normalized unbundled presentation of the continuous dual of C∞_c(B).
-- Values outside IsTest are deliberately zero; no topology on this total
-- function space is being asserted to be the test-function topology.
structure Distribution where
  apply : (E → ℂ) → ℂ
  off_test : ∀ ψ, ¬ IsTest ψ → apply ψ = 0
  map_zero : apply (fun _ => 0) = 0
  map_add : ∀ ψ χ, IsTest ψ → IsTest χ →
    apply (fun x => ψ x + χ x) = apply ψ + apply χ
  map_smul : ∀ c : ℂ, ∀ ψ, IsTest ψ →
    apply (fun x => c * ψ x) = c * apply ψ
  order_bound : ∀ K : Set E, IsCompact K → K ⊆ B →
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ, IsTest ψ → tsupport ψ ⊆ K →
        ∀ R : ℝ, 0 ≤ R → JetBound K N ψ R → ‖apply ψ‖ ≤ C * R

abbrev SystemDistribution := I → Distribution
noncomputable def Represents (u : SystemDistribution) (f : E → I → ℂ) : Prop :=
  ∀ i ψ, IsTest ψ →
    (u i).apply ψ = ∫ x in B, ψ x * f x i
noncomputable def regularAction (F : E → I → ℂ) (i : I) (ψ : E → ℂ) : ℂ :=
  if IsTest ψ then ∫ z in B, ψ z * F z i else 0
noncomputable def CoordL1 (F : E → I → ℂ) : Prop :=
  ∀ i, LocallyIntegrableOn (fun z => F z i) B volume

theorem test_zero : IsTest (fun _ => 0) := by
  exact ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem test_add {ψ χ : E → ℂ} (hψ : IsTest ψ) (hχ : IsTest χ) :
    IsTest (fun x => ψ x + χ x) := by
  refine ⟨hψ.1.add hχ.1, hψ.2.1.add hχ.2.1, ?_⟩
  exact tsupport_add.trans (union_subset hψ.2.2 hχ.2.2)

theorem test_mul {ψ : E → ℂ} (c : ℂ) (hψ : IsTest ψ) :
    IsTest (fun x => c * ψ x) := by
  refine ⟨contDiff_const.mul hψ.1, hψ.2.1.mul_left, ?_⟩
  exact tsupport_mul_subset_right.trans hψ.2.2

theorem product_zero_off {ψ : E → ℂ} {K : Set E} (h : tsupport ψ ⊆ K)
    (F : E → I → ℂ) (i : I) (x : E) (hx : x ∉ K) : ψ x * F x i = 0 := by
  have : ψ x = 0 := by
    by_contra hn
    exact hx (h (subset_closure (Function.mem_support.mpr hn)))
  simp [this]

theorem product_integrable (F : E → I → ℂ) (hF : CoordL1 F) (i : I)
    {ψ : E → ℂ} (hψ : IsTest ψ) : Integrable (fun x => ψ x * F x i) := by
  have hi := (hF i).integrableOn_compact_subset hψ.2.2 hψ.2.1
  have hp := IntegrableOn.continuousOn_mul hψ.1.continuous.continuousOn hi hψ.2.1
  exact hp.integrable_of_forall_not_mem_eq_zero (product_zero_off (Subset.refl _) F i)

theorem regular_off (F : E → I → ℂ) (i : I) :
    ∀ ψ, ¬ IsTest ψ → regularAction F i ψ = 0 := by
  intro ψ hψ
  simp [regularAction, hψ]

theorem regular_zero (F : E → I → ℂ) (hF : CoordL1 F) (i : I) :
    regularAction F i (fun _ => 0) = 0 := by
  simp [regularAction]

theorem regular_add (F : E → I → ℂ) (hF : CoordL1 F) (i : I) :
    ∀ ψ χ, IsTest ψ → IsTest χ → regularAction F i (fun x => ψ x + χ x) =
      regularAction F i ψ + regularAction F i χ := by
  intro ψ χ hψ hχ
  simp only [regularAction, if_pos hψ, if_pos hχ, if_pos (test_add hψ hχ)]
  simp_rw [add_mul]
  exact integral_add (product_integrable F hF i hψ).integrableOn
    (product_integrable F hF i hχ).integrableOn

theorem regular_smul (F : E → I → ℂ) (hF : CoordL1 F) (i : I) :
    ∀ c : ℂ, ∀ ψ, IsTest ψ → regularAction F i (fun x => c * ψ x) =
      c * regularAction F i ψ := by
  intro c ψ hψ
  simp only [regularAction, if_pos hψ, if_pos (test_mul c hψ)]
  simp_rw [mul_assoc]
  exact integral_const_mul c _

theorem order_zero_bound (F : E → I → ℂ) (hF : CoordL1 F) (i : I)
    (K : Set E) (hK : IsCompact K) (hKB : K ⊆ B)
    (ψ : E → ℂ) (hψ : IsTest ψ) (hs : tsupport ψ ⊆ K)
    (R : ℝ) (hR : 0 ≤ R) (hj : JetBound K 0 ψ R) :
    ‖regularAction F i ψ‖ ≤ (∫ x in K, ‖F x i‖) * R := by
  have hp := product_integrable F hF i hψ
  have heq : (∫ x in B, ψ x * F x i) = ∫ x in K, ψ x * F x i := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (product_zero_off hψ.2.2 F i),
      setIntegral_eq_integral_of_forall_compl_eq_zero (product_zero_off hs F i)]
  rw [regularAction, if_pos hψ, heq]
  calc
    ‖∫ x in K, ψ x * F x i‖ ≤ ∫ x in K, ‖ψ x * F x i‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K, ‖F x i‖ * R := by
      apply integral_mono_ae hp.integrableOn.norm
        (((hF i).integrableOn_compact_subset hKB hK).norm.mul_const R)
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_mul, mul_comm ‖ψ x‖]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [norm_iteratedFDeriv_zero] using hj 0 (le_refl 0) x hx)
        (norm_nonneg _)
    _ = (∫ x in K, ‖F x i‖) * R := integral_mul_const R _

theorem regular_bound (F : E → I → ℂ) (hF : CoordL1 F) (i : I) :
    ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, IsTest ψ → tsupport ψ ⊆ K →
        ∀ R : ℝ, 0 ≤ R → JetBound K N ψ R → ‖regularAction F i ψ‖ ≤ C * R := by
  intro K hK hKB
  exact ⟨0, ∫ x in K, ‖F x i‖, integral_nonneg (fun _ => norm_nonneg _),
    order_zero_bound F hF i K hK hKB⟩

noncomputable def regular (F : E → I → ℂ) (hF : CoordL1 F) : SystemDistribution :=
  fun i => { apply := regularAction F i
             off_test := regular_off F i
             map_zero := regular_zero F hF i
             map_add := regular_add F hF i
             map_smul := regular_smul F hF i
             order_bound := regular_bound F hF i }

theorem regular_represents (F : E → I → ℂ) (hF : CoordL1 F) :
    Represents (regular F hF) F := by
  intro i ψ hψ
  exact if_pos hψ

theorem zeroL1 : CoordL1 (fun _ _ => 0) := fun _ => locallyIntegrableOn_zero

noncomputable def zeroDistribution : SystemDistribution := regular (fun _ _ => 0) zeroL1

theorem zero_represents : Represents zeroDistribution (fun _ _ => 0) :=
  regular_represents _ zeroL1

end RegularDistribution1545
