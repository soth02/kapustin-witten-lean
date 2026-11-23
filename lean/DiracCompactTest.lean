import DiracKernelSmooth
import DiracLeftIdentity

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation KWPrincipalSymbol
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory
open scoped ContDiff BigOperators

theorem integrable_smooth_compact_product (f g : Point → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hc : HasCompactSupport g) :
    Integrable (fun y => f y*g y) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
    (hc.mono (by intro y hy hz; exact hy (by simp [hz])))

theorem scalar_test_pairing (epsilon : ℝ) (he : epsilon ≠ 0)
    (x : Point) (r a c : Fin 8) (i : Fin 4) (g : Point → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hc : HasCompactSupport g) :
    (∫ y, kernel epsilon (x-y) r a * (symbol i a c * coordDeriv g y i)) =
      ∫ y, (coordDeriv (fun z => kernel epsilon z r a) (x-y) i * symbol i a c) * g y := by
  have h := reflected_kernel_test epsilon he x r a i g hg hc
  have h1 : (fun y => kernel epsilon (x-y) r a*(symbol i a c*coordDeriv g y i)) =
      fun y => symbol i a c*(kernel epsilon (x-y) r a*coordDeriv g y i) := by
    funext y
    ring
  have h2 : (fun y => (coordDeriv (fun z => kernel epsilon z r a) (x-y) i * symbol i a c)*g y) =
      fun y => symbol i a c*(coordDeriv (fun z => kernel epsilon z r a) (x-y) i*g y) := by
    funext y
    ring
  rw [h1,h2,integral_const_mul,integral_const_mul,h]

theorem integrated_left_kernel (epsilon : ℝ) (he : epsilon ≠ 0)
    (x : Point) (r : Fin 8) (g : Fin 8 → Point → ℝ)
    (hg : ∀c,ContDiff ℝ (∞ : WithTop ℕ∞) (g c))
    (hc : ∀c,HasCompactSupport (g c)) :
    (∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,
      ∫y,(coordDeriv (fun z => kernel epsilon z r a) (x-y) i*symbol i a c)*g c y) =
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*g r y := by
  let T : Fin 4 → Fin 8 → Fin 8 → Point → ℝ :=
    fun i a c y => (coordDeriv (fun z => kernel epsilon z r a) (x-y) i*symbol i a c)*g c y
  have hT (i : Fin 4) (a c : Fin 8) : Integrable (T i a c) := by
    apply integrable_smooth_compact_product _ (g c) _ (hg c) (hc c)
    exact (reflection_smooth _ (KWA3CoreIBP.D_smooth _ (kernel_smooth epsilon he r a) i) x).mul
      contDiff_const
  have heq : (∫y,∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,T i a c y) =
      ∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,∫y,T i a c y := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun a _ =>
      integrable_finset_sum _ (fun c _ => hT i a c)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun c _ => hT i a c))]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_finset_sum _ (fun c _ => hT i a c)
  change (∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,∫y,T i a c y) = _
  rw [← heq]
  apply integral_congr_ae
  filter_upwards [] with y
  have hsum : (∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,T i a c y) =
      ∑c:Fin 8,leftDiracKernel epsilon (x-y) r c*g c y := by
    unfold T leftDiracKernel
    simp_rw [Finset.sum_mul]
    calc
      _ = ∑i:Fin 4,∑c:Fin 8,∑a:Fin 8,
          (coordDeriv (fun z => kernel epsilon z r a) (x-y) i*symbol i a c)*g c y := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hsum,left_dirac_kernel_identity epsilon (x-y) (denominator_pos epsilon he _).ne']
  simp [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,ite_mul,mul_ite]

/-- Exact regularized compact-test reconstruction for every one of the eight
symbol slots. This is prior to the epsilon-to-zero limit and mass normalization. -/
theorem compact_test_regularized_pairing (epsilon : ℝ) (he : epsilon ≠ 0)
    (x : Point) (r : Fin 8) (g : Fin 8 → Point → ℝ)
    (hg : ∀c,ContDiff ℝ (∞ : WithTop ℕ∞) (g c))
    (hc : ∀c,HasCompactSupport (g c)) :
    (∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,
      ∫y,kernel epsilon (x-y) r a*(symbol i a c*coordDeriv (g c) y i)) =
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*g r y := by
  simp_rw [scalar_test_pairing epsilon he x r _ _ _ _ (hg _) (hc _)]
  exact integrated_left_kernel epsilon he x r g hg hc

/-- The same identity simultaneously retains all eight field slots and all
three Lie-algebra components; there is no scalar or Cartan ansatz restriction. -/
theorem compact_test_regularized_all_components (epsilon : ℝ) (he : epsilon ≠ 0)
    (x : Point) (r : Fin 8) (g : Fin 8 → Fin 3 → Point → ℝ)
    (hg : ∀c k,ContDiff ℝ (∞ : WithTop ℕ∞) (g c k))
    (hc : ∀c k,HasCompactSupport (g c k)) (k : Fin 3) :
    (∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,
      ∫y,kernel epsilon (x-y) r a*(symbol i a c*coordDeriv (g c k) y i)) =
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*g r k y :=
  compact_test_regularized_pairing epsilon he x r (fun c => g c k)
    (fun c => hg c k) (fun c => hc c k)

end KWDiracKernel
