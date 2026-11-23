import A3PhysicalWeakConsumer

noncomputable section
set_option maxHeartbeats 0
namespace KWA3PhysicalIntegrals
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWStaticKWAlgebra KWStaticKWReconstruction KWOperatorConjugation
open KWA3PhysicalWeakRows KWA3PhysicalWeakField KWA3SmoothCoreTools KWA3CoreIBP
open MeasureTheory Set Filter
open scoped ContDiff

/-- All local quadratic products are genuine integrable functions. -/
theorem local_quadratic_product (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (K : Set Point) (hK : IsCompact K) (a b : Slot) :
    Integrable (fun p => coefficient (physicalField d s nu X) p a *
      coefficient (physicalField d s nu X) p b) (halfSpaceMeasure.restrict K) :=
  (physical_value_local_memLp d s hg nu hnu X K hK a).integrable_mul
    (physical_value_local_memLp d s hg nu hnu X K hK b)

theorem bracket_integrable {μ : Measure Point} (A B : Point → Vec)
    (hA : ∀ k, MemLp (fun p => A p k) 2 μ) (hB : ∀ k, MemLp (fun p => B p k) 2 μ)
    (k : Fin 3) : Integrable (fun p => bracket (A p) (B p) k) μ := by
  fin_cases k <;> simp only [bracket,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  all_goals exact ((hA _).integrable_mul (hB _)).sub ((hA _).integrable_mul (hB _))

theorem hodge_integrable {μ : Measure Point} (F : Point → Fin 4 → Fin 4 → Vec)
    (hF : ∀ i j k, Integrable (fun p => F p i j k) μ) (i j : Fin 4) (k : Fin 3) :
    Integrable (fun p => hodge (F p) i j k) μ := by
  fin_cases i <;> fin_cases j <;>
    simp only [hodge,Pi.neg_apply,Pi.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three]
  all_goals first | exact hF _ _ _ | exact (hF _ _ _).neg | exact integrable_zero _ _ _

theorem kwRow_integrable {μ : Measure Point} (A P : Point → Fields) (dA dP : Point → Jets)
    (hA : ∀ i k, MemLp (fun p => A p i k) 2 μ)
    (hP : ∀ i k, MemLp (fun p => P p i k) 2 μ)
    (hdA : ∀ j i k, Integrable (fun p => dA p j i k) μ)
    (hdP : ∀ j i k, Integrable (fun p => dP p j i k) μ)
    (i j : Fin 4) (k : Fin 3) : Integrable (fun p => kwRow (A p) (P p) (dA p) (dP p) i j k) μ := by
  have he (a b c) : Integrable (fun p => KWStaticKWAlgebra.exterior (A p) (P p) (dP p) a b c) μ :=
    (((hdP a b c).sub (hdP b a c)).add
      (bracket_integrable _ _ (hA a) (hP b) c)).sub
        (bracket_integrable _ _ (hA b) (hP a) c)
  exact ((((hdA i j k).sub (hdA j i k)).add
    (bracket_integrable _ _ (hA i) (hA j) k)).sub
    (bracket_integrable _ _ (hP i) (hP j) k)).add
      (hodge_integrable _ he i j k)

theorem codivergence_integrable {μ : Measure Point} (A P : Point → Fields) (dP : Point → Jets)
    (hA : ∀ i k, MemLp (fun p => A p i k) 2 μ)
    (hP : ∀ i k, MemLp (fun p => P p i k) 2 μ)
    (hdP : ∀ j i k, Integrable (fun p => dP p j i k) μ)
    (k : Fin 3) : Integrable (fun p => codivergence (A p) (P p) (dP p) k) μ := by
  have ht (i) := (hdP i i k).add (bracket_integrable _ _ (hA i) (hP i) k)
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3) |>.neg

theorem gaugeS_integrable {μ : Measure Point} (A P a b : Point → Fields) (da : Point → Jets)
    (hA : ∀ i k, MemLp (fun p => A p i k) 2 μ)
    (hP : ∀ i k, MemLp (fun p => P p i k) 2 μ)
    (ha : ∀ i k, MemLp (fun p => a p i k) 2 μ)
    (hb : ∀ i k, MemLp (fun p => b p i k) 2 μ)
    (hda : ∀ j i k, Integrable (fun p => da p j i k) μ)
    (k : Fin 3) : Integrable (fun p => gaugeS (A p) (P p) (a p) (b p) (da p) k) μ := by
  have ht (i) := ((hda i i k).add (bracket_integrable _ _ (hA i) (ha i) k)).add
    (bracket_integrable _ _ (hP i) (hb i) k)
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)

/-- Local polynomial integrability of all eight literal rows, assuming
only local L2 values and integrable derivative slots. -/
theorem componentRows_integrable {μ : Measure Point} (B v : Correction)
    (dv : Point → Fin 4 → Slot → ℝ)
    (hB : ∀ j i k, MemLp (fun p => coefficient B p (j,i,k)) 2 μ)
    (hv : ∀ j i k, MemLp (fun p => coefficient v p (j,i,k)) 2 μ)
    (hdB : ∀ j i k, Integrable (fun p => derivatives B.1 p j i k) μ ∧
      Integrable (fun p => derivatives B.2 p j i k) μ)
    (hdv : ∀ j i k l, Integrable (fun p => dv p j (i,k,l)) μ)
    (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => componentRows B v dv p r k) μ := by
  have hBa (i k) : MemLp (fun p => B.1 p i k) 2 μ := hB 0 i k
  have hBp (i k) : MemLp (fun p => B.2 p i k) 2 μ := hB 1 i k
  have hva (i k) : MemLp (fun p => v.1 p i k) 2 μ := hv 0 i k
  have hvp (i k) : MemLp (fun p => v.2 p i k) 2 μ := hv 1 i k
  have hA (i k) := (hBa i k).add (hva i k)
  have hP (i k) := (hBp i k).add (hvp i k)
  have hdA (j i k) := ((hdB j i k).1).add (hdv j 0 i k)
  have hdP (j i k) := ((hdB j i k).2).add (hdv j 1 i k)
  have hQ (i j : Fin 4) := kwRow_integrable _ _ _ _ hA hP hdA hdP i j k
  have hG := codivergence_integrable _ _ _ hA hP hdP k
  have hS := gaugeS_integrable _ _ _ _ _ hBa hBp hva hvp (fun j i k => hdv j 0 i k) k
  fin_cases r
  all_goals first | exact hQ _ _ | exact hG | exact hS

end KWA3PhysicalIntegrals
