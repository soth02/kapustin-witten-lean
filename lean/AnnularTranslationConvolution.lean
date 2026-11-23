import AnnularTranslationSmooth
import NewtonMassScale

/-! Translating the annular kernel costs the scalar value alone. No derivative
of the scalar field is present in either the hypotheses or the bound. -/
noncomputable section
set_option autoImplicit false
namespace KWAnnularTranslation
open KWA3ScalarRescaleDefs KWScalarHessianConsumer MeasureTheory Set Metric Filter
open KWNewtonKernel (newton)
open scoped ContDiff Topology NNReal

theorem compact_convolution_translation (k : Spatial→ℝ) (L : ℝ≥0)
    (hk : LipschitzWith L k) (S : Set Spatial) (hS : IsCompact S)
    (f : Spatial→ℝ) (hf : Continuous f) (hfs : tsupport f⊆S)
    (A : ℝ) (hA : 0≤A) (hvalue : ∀z∈S,|f z|≤A) (x y : Spatial) :
    |(∫z,f z*k (x-z))-(∫z,f z*k (y-z))|≤
      A*L*dist x y*(volume S).toReal := by
  have hfc : HasCompactSupport f := hS.of_isClosed_subset isClosed_closure hfs
  have hi (x : Spatial) : Integrable (fun z=>f z*k (x-z)) :=
    (hf.mul (hk.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (scalar_localized_compact f _ hfc)
  rw [←integral_sub (hi x) (hi y)]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S) (fun z hz=>by
    have hz' : z∉tsupport f := fun h=>hz (hfs h)
    have hfz : f z=0 := by
      by_contra hn
      exact hz' (subset_closure hn)
    simp [hfz])]
  rw [←Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
  intro z hz
  rw [←mul_sub,Real.norm_eq_abs,abs_mul]
  have hdist : dist (x-z) (y-z)=dist x y := dist_sub_right x y z
  have hb : |k (x-z)-k (y-z)|≤L*dist x y := by
    simpa only [Real.dist_eq,hdist] using hk.dist_le_mul (x-z) (y-z)
  exact (mul_le_mul (hvalue z hz) hb (abs_nonneg _) hA).trans_eq (by ring)

theorem actual_error_convolution_translation (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (i j : Fin 3)
    (S : Set Spatial) (hS : IsCompact S) :
    ∃ C : ℝ,0≤C ∧ ∀(f : Spatial→ℝ),Continuous f→tsupport f⊆S→
      ∀(A : ℝ),0≤A→(∀z∈S,|f z|≤A)→∀x y : Spatial,
        |(∫z,f z*cutoffError chi (fun w=>hessian (newton 0) w i j) (x-z))-
          (∫z,f z*cutoffError chi (fun w=>hessian (newton 0) w i j) (y-z))|≤
            C*A*dist x y := by
  obtain ⟨L,hL⟩ := actual_error_lipschitz chi hc hcc ho i j
  refine ⟨L*(volume S).toReal,mul_nonneg L.coe_nonneg ENNReal.toReal_nonneg,?_⟩
  intro f hf hfs A hA hvalue x y
  exact (compact_convolution_translation _ L hL S hS f hf hfs A hA hvalue x y).trans_eq
    (by ring)

theorem translated_pairing_eq_convolution (f k : Spatial→ℝ) (x : Spatial) :
    (∫z,f (x+z)*k z)=∫z,f z*k (z-x) := by
  have h := integral_add_left_eq_self x (μ:=volume) (f:=fun z=>f z*k (z-x))
  simpa only [add_sub_cancel_left] using h

theorem compact_translated_pairing (k : Spatial→ℝ) (L : ℝ≥0)
    (hk : LipschitzWith L k) (S : Set Spatial) (hS : IsCompact S)
    (f : Spatial→ℝ) (hf : Continuous f) (hfs : tsupport f⊆S)
    (A : ℝ) (hA : 0≤A) (hvalue : ∀z∈S,|f z|≤A) (x y : Spatial) :
    |(∫z,f (x+z)*k z)-(∫z,f (y+z)*k z)|≤
      A*L*dist x y*(volume S).toReal := by
  have hn : LipschitzWith L (fun z=>k (-z)) := by
    simpa only [mul_one,Function.comp_def] using hk.comp LipschitzWith.id.neg
  have h := compact_convolution_translation _ L hn S hS f hf hfs A hA hvalue x y
  simpa only [translated_pairing_eq_convolution,neg_sub] using h

theorem actual_error_translated_pairing (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (i j : Fin 3)
    (S : Set Spatial) (hS : IsCompact S) :
    ∃ C : ℝ,0≤C ∧ ∀(f : Spatial→ℝ),Continuous f→tsupport f⊆S→
      ∀(A : ℝ),0≤A→(∀z∈S,|f z|≤A)→∀x y : Spatial,
        |(∫z,f (x+z)*cutoffError chi (fun w=>hessian (newton 0) w i j) z)-
          (∫z,f (y+z)*cutoffError chi (fun w=>hessian (newton 0) w i j) z)|≤
            C*A*dist x y := by
  obtain ⟨L,hL⟩ := actual_error_lipschitz chi hc hcc ho i j
  refine ⟨L*(volume S).toReal,mul_nonneg L.coe_nonneg ENNReal.toReal_nonneg,?_⟩
  intro f hf hfs A hA hvalue x y
  exact (compact_translated_pairing _ L hL S hS f hf hfs A hA hvalue x y).trans_eq
    (by ring)

theorem actual_error_translated_pairing_uniform (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (S : Set Spatial) (hS : IsCompact S) :
    ∃ C : ℝ,0≤C ∧ ∀(f : Spatial→ℝ),Continuous f→tsupport f⊆S→
      ∀(A : ℝ),0≤A→(∀z∈S,|f z|≤A)→∀(x y : Spatial) (i j : Fin 3),
        |(∫z,f (x+z)*cutoffError chi (fun w=>hessian (newton 0) w i j) z)-
          (∫z,f (y+z)*cutoffError chi (fun w=>hessian (newton 0) w i j) z)|≤
            C*A*dist x y := by
  choose C hC hb using fun i j=>actual_error_translated_pairing chi hc hcc ho i j S hS
  let T : ℝ := ∑i : Fin 3,∑j : Fin 3,C i j
  have hT : 0≤T := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hC i j))
  refine ⟨T,hT,?_⟩
  intro f hf hfs A hA hvalue x y i j
  have hij : C i j≤T :=
    (Finset.single_le_sum (fun k _=>hC i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>hC k l)) (Finset.mem_univ i))
  exact (hb i j f hf hfs A hA hvalue x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hA) dist_nonneg)

end KWAnnularTranslation
