import WeakKernelPairing
import DiracLeftIdentity

/-! The actual left Dirac identity now applies to compact weak fields.
Every integral is proved integrable before finite sums are rearranged. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakDirac
open KWTargetPerturbation KWPrincipalSymbol KWWeakScalar KWDiracKernel
open KWA3CoreIBP MeasureTheory Set
open scoped ContDiff

theorem weak_scalar_symbol_pairing (g : Point→ℝ) (dg : Fin 4→Point→ℝ)
    (S : Set Point) (hw : CompactWeakScalar g dg S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r a c : Fin 8) (i : Fin 4) :
    (∫y,kernel epsilon (x-y) r a*(symbol i a c*dg i y))=
      ∫y,(D (fun z=>kernel epsilon z r a) i (x-y)*symbol i a c)*g y := by
  have h := reflected_kernel_pairing g dg S hw epsilon he x r a i
  have hl : (fun y=>kernel epsilon (x-y) r a*(symbol i a c*dg i y))=
      fun y=>symbol i a c*(kernel epsilon (x-y) r a*dg i y) := by funext y;ring
  have hr : (fun y=>(D (fun z=>kernel epsilon z r a) i (x-y)*symbol i a c)*g y)=
      fun y=>symbol i a c*(D (fun z=>kernel epsilon z r a) i (x-y)*g y) := by funext y;ring
  rw [hl,hr,integral_const_mul,integral_const_mul,h]

theorem weak_integrated_left_kernel (g : Fin 8→Point→ℝ)
    (dg : Fin 8→Fin 4→Point→ℝ) (S : Set Point)
    (hw : ∀c,CompactWeakScalar (g c) (dg c) S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r : Fin 8) :
    (∑i : Fin 4,∑a : Fin 8,∑c : Fin 8,
      ∫y,(D (fun z=>kernel epsilon z r a) i (x-y)*symbol i a c)*g c y)=
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*g r y := by
  let T : Fin 4→Fin 8→Fin 8→Point→ℝ := fun i a c y=>
    (D (fun z=>kernel epsilon z r a) i (x-y)*symbol i a c)*g c y
  have hT (i : Fin 4) (a c : Fin 8) : Integrable (T i a c) := by
    exact compact_multiplier_integrable (g c) _ S (hw c).value_integrable
      (hw c).compact (hw c).value_support
      (((reflection_smooth _ (D_smooth _ (kernel_smooth epsilon he r a) i) x).mul
        contDiff_const).continuous)
  have hsum : (∫y,∑i : Fin 4,∑a : Fin 8,∑c : Fin 8,T i a c y)=
      ∑i : Fin 4,∑a : Fin 8,∑c : Fin 8,∫y,T i a c y := by
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun a _=>
      integrable_finset_sum _ (fun c _=>hT i a c)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun a _=>integrable_finset_sum _ (fun c _=>hT i a c))]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_finset_sum _ (fun c _=>hT i a c)
  change (∑i : Fin 4,∑a : Fin 8,∑c : Fin 8,∫y,T i a c y)=_
  rw [←hsum]
  apply integral_congr_ae
  filter_upwards [] with y
  have hpoint : (∑i : Fin 4,∑a : Fin 8,∑c : Fin 8,T i a c y)=
      ∑c : Fin 8,leftDiracKernel epsilon (x-y) r c*g c y := by
    unfold T leftDiracKernel
    simp_rw [Finset.sum_mul]
    calc
      _ = ∑i : Fin 4,∑c : Fin 8,∑a : Fin 8,
          (D (fun z=>kernel epsilon z r a) i (x-y)*symbol i a c)*g c y := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hpoint,left_dirac_kernel_identity epsilon (x-y) (denominator_pos epsilon he _).ne']
  simp [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,ite_mul,mul_ite]

theorem weak_regularized_reconstruction (g : Fin 8→Point→ℝ)
    (dg : Fin 8→Fin 4→Point→ℝ) (S : Set Point)
    (hw : ∀c,CompactWeakScalar (g c) (dg c) S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r : Fin 8) :
    (∑i : Fin 4,∑a : Fin 8,∑c : Fin 8,
      ∫y,kernel epsilon (x-y) r a*(symbol i a c*dg c i y))=
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*g r y := by
  simp_rw [weak_scalar_symbol_pairing _ _ S (hw _) epsilon he x r]
  exact weak_integrated_left_kernel g dg S hw epsilon he x r

theorem weak_source_integrable (g : Fin 8→Point→ℝ)
    (dg : Fin 8→Fin 4→Point→ℝ) (S : Set Point)
    (hw : ∀c,CompactWeakScalar (g c) (dg c) S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r a : Fin 8) :
    Integrable (fun y=>kernel epsilon (x-y) r a*
      (∑i : Fin 4,∑c : Fin 8,symbol i a c*dg c i y)) := by
  simp_rw [Finset.mul_sum]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro c _
  have h := ((reflected_kernel_integrability _ _ S (hw c) epsilon he x r a i).1).const_mul
    (symbol i a c)
  exact h.congr (Filter.Eventually.of_forall (fun y=>by ring))

/-- All eight principal output rows remain in the literal convolution.
The right side is regularized mass paired with the same compact weak field. -/
theorem weak_principal_reconstruction (g : Fin 8→Point→ℝ)
    (dg : Fin 8→Fin 4→Point→ℝ) (S : Set Point)
    (hw : ∀c,CompactWeakScalar (g c) (dg c) S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r : Fin 8) :
    (∑a : Fin 8,∫y,kernel epsilon (x-y) r a*
      (∑i : Fin 4,∑c : Fin 8,symbol i a c*dg c i y))=
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*g r y := by
  rw [←weak_regularized_reconstruction g dg S hw epsilon he x r,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hi (i : Fin 4) (c : Fin 8) :
      Integrable (fun y=>kernel epsilon (x-y) r a*(symbol i a c*dg c i y)) := by
    have h := ((reflected_kernel_integrability _ _ S (hw c) epsilon he x r a i).1).const_mul
      (symbol i a c)
    exact h.congr (Filter.Eventually.of_forall (fun y=>by ring))
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun c _=>hi i c))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finset_sum _ (fun c _=>hi i c)

end KWWeakDirac
