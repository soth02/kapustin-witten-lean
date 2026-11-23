import Small379
import OperatorEnergyTransport

/-!
# Job energy-stepc3-knotoutmeas-lean-393 (ENERGY-STEPC3-KNOTOUTMEAS-Lean): `KnotOutMeas p` for every `p`

`KnotOutMeas p` (Small379.lean:22-24) asks that `knotHOutN p v = pack ∘ normalize ∘ rowsWith (knotA p) (knotPhi p) v`
be a.e.-strongly measurable for `SliceCore v`.  Every entry of the 110 rows is a polynomial in the knot background
entries (measurable: rational functions of `z` and `knotR p = sqrt (...)`), the values `valueAt v z` and the
coordinate derivatives `derivAt v z j` (measurable for `SliceCore v`: accepted 015 `measurable_valueAt`,
`measurable_derivAt`, OperatorEnergyTransport.lean:88-96).  So `KnotOutMeas p` holds for every real `p`, with no
hypothesis on `d`, and `seamSmall_of_ptDiff` loses its `KnotOutMeas` binder.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3KnotOutMeas393

open MeasureTheory KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWEnergyStepC3S10N349 KWEnergyStepC3AK083N361 KWEnergyStepC3SeamSmall379

theorem measurable_knotR (p : ℝ) : Measurable (knotR p) :=
  (Real.continuous_sqrt.comp (by fun_prop)).measurable

theorem measurable_knotA (p : ℝ) (i : Fin 4) (k : Fin 3) : Measurable (fun z => knotA p z i k) := by
  have hR := measurable_knotR p
  fin_cases i <;> fin_cases k <;> simp [knotA] <;> fun_prop

theorem measurable_knotPhi (p : ℝ) (i : Fin 4) (k : Fin 3) : Measurable (fun z => knotPhi p z i k) := by
  have hR := measurable_knotR p
  fin_cases i <;> fin_cases k <;> simp [knotPhi] <;> fun_prop

theorem measurable_bracket {f g : SpatialPoint → Vec} (hf : ∀ k, Measurable fun z => f z k)
    (hg : ∀ k, Measurable fun z => g z k) (k : Fin 3) : Measurable fun z => bracket (f z) (g z) k := by
  fin_cases k
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

/-- Every entry of the 110 knot rows is measurable for a `SliceCore` input. -/
theorem measurable_knotRows (p : ℝ) {v : SliceCorrection} (hv : KWA3SliceCore.SliceCore v)
    (ρ : Fin 8) (k : Fin 3) : Measurable fun z => knotRows p v z ρ k := by
  have hA := measurable_knotA p
  have hP := measurable_knotPhi p
  have hV := measurable_slot_sp (measurable_valueAt hv)
  have hD : ∀ j s, Measurable fun z => derivAt v z j s := fun j => measurable_slot_sp (measurable_derivAt hv j)
  have ha : ∀ l k, Measurable fun z => aAt v z l k := fun l k => hV (0, l, k)
  have hb : ∀ l k, Measurable fun z => bAt v z l k := fun l k => hV (1, l, k)
  have hpa : ∀ l i k, Measurable fun z => partialA v z l i k := by
    intro l i k
    fin_cases i
    · exact measurable_const
    · exact hD 0 (0, l, k)
    · exact hD 1 (0, l, k)
    · exact hD 2 (0, l, k)
  have hpb : ∀ l i k, Measurable fun z => partialB v z l i k := by
    intro l i k
    fin_cases i
    · exact measurable_const
    · exact hD 0 (1, l, k)
    · exact hD 1 (1, l, k)
    · exact hD 2 (1, l, k)
  have hcA : ∀ i l k, Measurable fun z => covAW (knotA p) v z i l k := fun i l k =>
    (hpa l i k).add (measurable_bracket (hA i) (ha l) k)
  have hcB : ∀ i l k, Measurable fun z => covBW (knotA p) v z i l k := fun i l k =>
    (hpb l i k).add (measurable_bracket (hA i) (hb l) k)
  have hC : ∀ i j k, Measurable fun z => rowCW (knotA p) (knotPhi p) v z i j k := fun i j k =>
    (((hcA i j k).sub (hcA j i k)).sub (measurable_bracket (hb i) (hP j) k)).sub
      (measurable_bracket (hP i) (hb j) k)
  have hB : ∀ i j k, Measurable fun z => rowBW (knotA p) (knotPhi p) v z i j k := fun i j k =>
    (((hcB i j k).sub (hcB j i k)).add (measurable_bracket (ha i) (hP j) k)).sub
      (measurable_bracket (ha j) (hP i) k)
  have hG : ∀ k, Measurable fun z => rowGW (knotA p) (knotPhi p) v z k := fun k =>
    (Finset.measurable_sum _ fun i _ => (hcB i i k).add (measurable_bracket (ha i) (hP i) k)).neg
  have hS : ∀ k, Measurable fun z => rowSW (knotA p) (knotPhi p) v z k := fun k =>
    Finset.measurable_sum _ fun i _ => (hcA i i k).add (measurable_bracket (hP i) (hb i) k)
  fin_cases ρ
  · exact (hC 0 1 k).add (hB 2 3 k)
  · exact (hC 0 2 k).sub (hB 1 3 k)
  · exact (hC 0 3 k).add (hB 1 2 k)
  · exact (hC 1 2 k).add (hB 0 3 k)
  · exact (hC 1 3 k).sub (hB 0 2 k)
  · exact (hC 2 3 k).add (hB 0 1 k)
  · exact hG k
  · exact hS k

theorem measurable_of_out {F : SpatialPoint → KWA3OutputL2.OutputValue} (h : ∀ q, Measurable fun z => F z q) :
    Measurable F :=
  (EuclideanSpace.measurableEquiv (Fin 8 × Fin 3)).symm.measurable.comp (measurable_pi_lambda _ h)

/-- The normalized knot model output is measurable for a `SliceCore` input. -/
theorem measurable_knotHOutN (p : ℝ) {v : SliceCorrection} (hv : KWA3SliceCore.SliceCore v) :
    Measurable (knotHOutN p v) := by
  have hR := measurable_knotRows p hv
  refine measurable_of_out fun q => ?_
  rcases q with ⟨ρ, k⟩
  fin_cases ρ
  · exact hR 7 k
  · exact hR 0 k
  · exact hR 1 k
  · exact hR 2 k
  · exact (hR 6 k).neg
  · exact hR 5 k
  · exact (hR 4 k).neg
  · exact hR 3 k

/-- **Card (b)**: `KnotOutMeas p` for every real `p` (in particular both knot centers of every `Data`). -/
theorem knotOutMeas (p : ℝ) : KnotOutMeas p := fun _ hv => (measurable_knotHOutN p hv).aestronglyMeasurable

/-- Card (b) at the two knot centers, every `d` (no `ValidData` needed). -/
theorem knotOutMeas_center (d : KWTargetApproximation.Data) (j : Fin 2) :
    KnotOutMeas (KWTargetApproximation.center d j) := knotOutMeas _

/-- **Card (c)**: `seamSmall_of_ptDiff` without the `KnotOutMeas` binder. -/
theorem seamSmall_of_ptDiff' (d : KWTargetApproximation.Data) (j : Fin 2) (dp om K0 : ℝ)
    (hom : 0 ≤ om) (hK : K0 * Calg0 * om < 1 / 2) (h : PtDiff d j dp om) :
    SeamSmall d j dp K0 :=
  seamSmall_of_ptDiff d j dp om K0 hom hK (knotOutMeas_center d j) h

/-- Outermost consumer adapter on the input path (L-17ce28842cd3): `knotSmall083_of_ptDiff` without `hM`. -/
theorem knotSmall083_of_ptDiff' (d : KWTargetApproximation.Data)
    (hP : ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp om : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ 0 ≤ om ∧
      K0 * Calg0 * om < 1 / 2 ∧ PtDiff d j dp om) :
    KnotSmall083 d :=
  knotSmall083_of_ptDiff d (fun j => knotOutMeas_center d j) hP

end KWEnergyStepC3KnotOutMeas393
