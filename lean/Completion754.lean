import Core754
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology RealInnerProductSpace
namespace KerRealStep5A5Completion754

noncomputable def coreRep {n : ℕ} (u : rayCore n) : ℝ → EuclideanSpace ℝ (Fin n) :=
  Classical.choose u.property
theorem coreRep_spec {n : ℕ} (u : rayCore n) :
    Continuous (coreRep u) ∧ HasCompactSupport (coreRep u) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x, x ≤ c → coreRep u x = 0) ∧
    ∃ hg : MemLp (coreRep u) 2 rayMeasure, hg.toLp (coreRep u) = u.val :=
  Classical.choose_spec u.property
noncomputable def coreRep_mem {n : ℕ} (u : rayCore n) : MemLp (coreRep u) 2 rayMeasure :=
  Classical.choose (coreRep_spec u).2.2.2
theorem coreRep_toLp {n : ℕ} (u : rayCore n) :
    (coreRep_mem u).toLp (coreRep u) = u.val :=
  Classical.choose_spec (coreRep_spec u).2.2.2
theorem coreRep_ae {n : ℕ} (u : rayCore n) :
    coreRep u =ᵐ[rayMeasure] (u.val : ℝ → EuclideanSpace ℝ (Fin n)) := by
  simpa only [coreRep_toLp] using (coreRep_mem u).coeFn_toLp.symm

/-- Null-set changes on the positive ray leave every positively anchored
oriented primitive unchanged. No pointwise regularity is used. -/
theorem ray_integral_congr {n : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfg : f =ᵐ[rayMeasure] g) {y : ℝ} (hy : 0 ≤ y) :
    (∫ s in (0 : ℝ)..y, f s) = ∫ s in (0 : ℝ)..y, g s := by
  apply intervalIntegral.integral_congr_ae_restrict
  apply ae_restrict_of_ae_restrict_of_subset _ hfg
  rw [uIoc_of_le hy]
  exact fun x hx => hx.1

noncomputable def hardyKernel {n : ℕ} (k : Fin 2)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (y ^ (k.val + 1))⁻¹ • ∫ s in (0 : ℝ)..y, (s ^ k.val) • f s
noncomputable def hardyConstant (k : Fin 2) : ℝ := if k = 0 then 2 else 2 / 3

theorem kernel_congr {n : ℕ} (k : Fin 2) {f g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfg : f =ᵐ[rayMeasure] g) : hardyKernel k f =ᵐ[rayMeasure] hardyKernel k g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  dsimp only [hardyKernel]
  congr 1
  apply ray_integral_congr _ hy.le
  filter_upwards [hfg] with s hs
  rw [hs]

theorem kernel_core_bound {n : ℕ} (k : Fin 2) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) {c : ℝ} (hc : 0 < c) (hz : ∀ x, x ≤ c → f x = 0)
    (hfm : MemLp f 2 rayMeasure) :
    MemLp (hardyKernel k f) 2 rayMeasure ∧
    (∫ y, ‖hardyKernel k f y‖ ^ 2 ∂rayMeasure) ≤
      hardyConstant k ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂rayMeasure := by
  fin_cases k
  · change MemLp (hardyKernel (0 : Fin 2) f) 2 rayMeasure ∧
      (∫ y, ‖hardyKernel (0 : Fin 2) f y‖ ^ 2 ∂rayMeasure) ≤
      hardyConstant (0 : Fin 2) ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂rayMeasure
    have hk : hardyKernel (0 : Fin 2) f = (fun y => y⁻¹ • ∫ s in (0 : ℝ)..y, f s) := by
      funext y; simp [hardyKernel]
    rw [hk]
    simpa [hardyConstant, rayMeasure, show (2 : ℝ)^2 = 4 by norm_num] using
      (KerRealStep5HardyPrimitiveFlux751.hardy_core f hf hc hz).1 hfm
  · change MemLp (hardyKernel (1 : Fin 2) f) 2 rayMeasure ∧
      (∫ y, ‖hardyKernel (1 : Fin 2) f y‖ ^ 2 ∂rayMeasure) ≤
      hardyConstant (1 : Fin 2) ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂rayMeasure
    have hk : hardyKernel (1 : Fin 2) f =
        (fun y => (y ^ 2)⁻¹ • ∫ s in (0 : ℝ)..y, s • f s) := by
      funext y; simp [hardyKernel]
    rw [hk]
    simpa [hardyConstant, show (2 / 3 : ℝ)^2 = 4 / 9 by norm_num] using
      normalized_core_two f hf hc hz hfm

noncomputable def coreOutput_mem {n : ℕ} (k : Fin 2) (u : rayCore n) :
    MemLp (hardyKernel k (coreRep u)) 2 rayMeasure := by
  obtain ⟨c, hc, hz⟩ := (coreRep_spec u).2.2.1
  exact (kernel_core_bound k _ (coreRep_spec u).1 hc hz (coreRep_mem u)).1
noncomputable def coreOutput {n : ℕ} (k : Fin 2) (u : rayCore n) : RayL2 n :=
  (coreOutput_mem k u).toLp (hardyKernel k (coreRep u))

theorem coreOutput_bound {n : ℕ} (k : Fin 2) (u : rayCore n) :
    ‖coreOutput k u‖ ≤ hardyConstant k * ‖u.val‖ := by
  have hC : 0 ≤ hardyConstant k := by fin_cases k <;> norm_num [hardyConstant]
  have hs : ‖coreOutput k u‖ ^ 2 ≤ (hardyConstant k * ‖u.val‖) ^ 2 := by
    obtain ⟨c, hc, hz⟩ := (coreRep_spec u).2.2.1
    have hb := (kernel_core_bound k _ (coreRep_spec u).1 hc hz (coreRep_mem u)).2
    rw [← toLp_sq _ (coreOutput_mem k u), ← toLp_sq _ (coreRep_mem u), coreRep_toLp] at hb
    simpa only [coreOutput, mul_pow] using hb
  nlinarith [norm_nonneg (coreOutput k u), norm_nonneg u.val, mul_nonneg hC (norm_nonneg u.val)]

theorem kernel_add {n : ℕ} (k : Fin 2) (f g : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hg : Continuous g) :
    hardyKernel k (f + g) = hardyKernel k f + hardyKernel k g := by
  funext y
  have hf' : Continuous (fun s : ℝ => s ^ k.val • f s) := (continuous_id.pow k.val).smul hf
  have hg' : Continuous (fun s : ℝ => s ^ k.val • g s) := (continuous_id.pow k.val).smul hg
  simp only [hardyKernel, Pi.add_apply, smul_add]
  rw [intervalIntegral.integral_add (hf'.intervalIntegrable 0 y)
    (hg'.intervalIntegrable 0 y), smul_add]

theorem kernel_smul {n : ℕ} (k : Fin 2) (a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    hardyKernel k (a • f) = a • hardyKernel k f := by
  funext y
  simp only [hardyKernel, Pi.smul_apply, smul_comm (y ^ (k.val + 1))⁻¹ a,
    smul_comm (_ ^ k.val) a, intervalIntegral.integral_smul]

theorem coreOutput_add {n : ℕ} (k : Fin 2) (u v : rayCore n) :
    coreOutput k (u + v) = coreOutput k u + coreOutput k v := by
  have hre : coreRep (u + v) =ᵐ[rayMeasure] coreRep u + coreRep v := by
    filter_upwards [coreRep_ae (u + v), coreRep_ae u, coreRep_ae v,
      Lp.coeFn_add u.val v.val] with y hsum hu hv he
    simpa only [Pi.add_apply, ← hu, ← hv] using hsum.trans he
  have hk := kernel_congr k hre
  rw [kernel_add k _ _ (coreRep_spec u).1 (coreRep_spec v).1] at hk
  apply Lp.ext
  filter_upwards [(coreOutput_mem k (u + v)).coeFn_toLp,
    (coreOutput_mem k u).coeFn_toLp, (coreOutput_mem k v).coeFn_toLp,
    Lp.coeFn_add (coreOutput k u) (coreOutput k v), hk] with y hs hu hv ha hk
  change (coreOutput k u : ℝ → EuclideanSpace ℝ (Fin n)) y = _ at hu
  change (coreOutput k v : ℝ → EuclideanSpace ℝ (Fin n)) y = _ at hv
  exact hs.trans (hk.trans (by simpa only [Pi.add_apply, hu, hv] using ha.symm))

theorem coreOutput_smul {n : ℕ} (k : Fin 2) (a : ℝ) (u : rayCore n) :
    coreOutput k (a • u) = a • coreOutput k u := by
  have hre : coreRep (a • u) =ᵐ[rayMeasure] a • coreRep u := by
    filter_upwards [coreRep_ae (a • u), coreRep_ae u, Lp.coeFn_smul a u.val]
      with y hs hu he
    simpa only [Pi.smul_apply, ← hu] using hs.trans he
  have hk := kernel_congr k hre
  rw [kernel_smul] at hk
  apply Lp.ext
  filter_upwards [(coreOutput_mem k (a • u)).coeFn_toLp,
    (coreOutput_mem k u).coeFn_toLp, Lp.coeFn_smul a (coreOutput k u), hk]
      with y hs hu ha hk
  change (coreOutput k u : ℝ → EuclideanSpace ℝ (Fin n)) y = _ at hu
  exact hs.trans (hk.trans (by simpa only [Pi.smul_apply, hu] using ha.symm))

noncomputable def coreOperator {n : ℕ} (k : Fin 2) : rayCore n →L[ℝ] RayL2 n :=
  LinearMap.mkContinuous
    { toFun := coreOutput k
      map_add' := coreOutput_add k
      map_smul' := coreOutput_smul k }
    (hardyConstant k) (coreOutput_bound k)

/-- Bounded extension to arbitrary half-line L2 classes. Identification with
the interval primitive of an arbitrary representative is a separate obligation. -/
noncomputable def hardyExtension {n : ℕ} (k : Fin 2) : RayL2 n →L[ℝ] RayL2 n :=
  (coreOperator k).extend (rayCore n).subtypeL (rayCore_dense n)
    (isUniformInducing_val _)

theorem hardyExtension_core {n : ℕ} (k : Fin 2) (u : rayCore n) :
    hardyExtension k u.val = coreOutput k u := by
  exact ContinuousLinearMap.extend_eq _ _ _ _ u

theorem hardyExtension_bound {n : ℕ} (k : Fin 2) (u : RayL2 n) :
    ‖hardyExtension k u‖ ≤ hardyConstant k * ‖u‖ := by
  exact (rayCore_dense n).induction_on u
    (isClosed_le (hardyExtension k).continuous.norm (continuous_const.mul continuous_norm)) (by
    intro v
    change ‖hardyExtension k v.val‖ ≤ hardyConstant k * ‖v.val‖
    rw [hardyExtension_core]
    exact coreOutput_bound k v)

end KerRealStep5A5Completion754
