import Smooth666
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Harm666
open Inner650

/-- the literal target (second and third conjuncts of `KWP7Ball459.HarmonicBall`). -/
noncomputable def HarmInterior663 : Prop :=
  ∀ (f : KWP7Ball459.Space → ℝ) (U : Set KWP7Ball459.Space), IsOpen U → closedBall 0 1 ⊆ U →
    ContDiffOn ℝ 2 f U →
      ContDiffOn ℝ 2 (fun x => f x - KWP7Ball459.newton f x) (ball 0 1) ∧
      ∀ x ∈ ball (0 : KWP7Ball459.Space) 1, KWP7Ball459.lap (fun x => f x - KWP7Ball459.newton f x) x = 0

/-- double-layer kernel components. -/
noncomputable def kk (i : Fin 3) (w : E) : ℝ := fderiv ℝ gamma w (axis i)

/-- the one named double-layer-kernel Prop allowed by (i-). -/
noncomputable def DoubleLayerHarmonic : Prop :=
  ∀ (i : Fin 3) (w : E), w ≠ 0 → KWP7Ball459.lap (kk i) w = 0

lemma kk_smooth (i : Fin 3) : ContDiffOn ℝ ⊤ (kk i) {w : E | w ≠ 0} :=
  (smooth_fderiv gamma gamma_smooth).clm_apply contDiffOn_const

theorem gamma_lap_zero (w : E) (hw : w ≠ 0) : KWP7Ball459.lap gamma w = 0 := by
  have h := (gamma_jet_off_zero hw).2.2
  unfold KWP7Ball459.lap
  simp_rw [gamma_second_eval hw] at h
  exact h

lemma dl_decomp (w : E) (z : E) :
    fderiv ℝ gamma w z = ∑ i : Fin 3, z i * kk i w := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z]
  simp [map_sum, kk, axis]

lemma sphere_sub (U : Set E) (hBU : closedBall (0 : E) 1 ⊆ U) (z : S) : (z : E) ∈ U :=
  hBU (sphere_subset_closedBall z.2)

lemma shift_fderiv (x : E) (z : E) (hw : z - x ≠ 0) :
    fderiv ℝ (fun y => gamma (y - x)) z = fderiv ℝ gamma (z - x) := by
  have h1 := gamma_hasFDerivAt hw
  have h2 := h1.comp z ((hasFDerivAt_id z).sub_const x)
  rw [h1.fderiv]
  simpa using h2.fderiv

section
variable (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hBU : closedBall (0 : E) 1 ⊆ U)
  (hf : ContDiffOn ℝ 2 f U)
include hU hBU hf


noncomputable def gi (i : Fin 3) (z : S) : ℝ := f z * (z : E) i
noncomputable def gc (z : S) : ℝ := -(fderiv ℝ f z z)

omit hU hBU hf in
noncomputable def Bf (x : E) : ℝ := (∑ i : Fin 3, L (gi f i) (kk i) x) + L (gc f) gamma x

lemma gi_cont (i : Fin 3) : Continuous (gi f i) :=
  (hf.continuousOn.comp_continuous continuous_subtype_val (sphere_sub U hBU)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)

lemma gc_cont : Continuous (gc f) :=
  (((hf.continuousOn_fderiv_of_isOpen hU one_le_two).comp_continuous continuous_subtype_val
    (sphere_sub U hBU)).clm_apply continuous_subtype_val).neg

theorem rep_eq (x : E) (hx : x ∈ ball (0 : E) 1) :
    f x - KWP7Ball459.newton f x = Bf f x := by
  rw [Ball663.greenRepBall459 f U hU hBU hf x hx]
  have hpt : ∀ z : S, f z * fderiv ℝ (fun y => gamma (y - x)) z z - gamma ((z : E) - x) * fderiv ℝ f z z
      = (∑ i : Fin 3, gi f i z • kk i ((z : E) - x)) + gc f z • gamma ((z : E) - x) := by
    intro z
    rw [shift_fderiv x z (sub_ne_zero_of_ball hx z), dl_decomp, Finset.mul_sum]
    simp only [gi, gc, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      f z * ((z : E) i * kk i ((z : E) - x)) = f z * (z : E) i * kk i ((z : E) - x))]
    ring
  simp_rw [hpt]
  have hci := fun i => layer_integrand_cont (gi f i) (gi_cont f U hU hBU hf i) (kk i) (kk_smooth i) x hx
  have hcc := layer_integrand_cont (gc f) (gc_cont f U hU hBU hf) gamma gamma_smooth x hx
  rw [integral_add, integral_finset_sum]
  · rfl
  · exact fun i _ => (hci i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (continuous_finset_sum _ (fun i _ => hci i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hcc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end

theorem harmInterior_of_dl (hDL : DoubleLayerHarmonic) : HarmInterior663 := by
  intro f U hU hBU hf
  have hgi := gi_cont f U hU hBU hf
  have hgc := gc_cont f U hU hBU hf
  have hEq : EqOn (fun x => f x - KWP7Ball459.newton f x) (Bf f) (ball 0 1) :=
    fun x hx => rep_eq f U hU hBU hf x hx
  refine ⟨?_, ?_⟩
  · refine ContDiffOn.congr ?_ hEq
    exact (ContDiffOn.sum fun i _ => layer_contDiffOn2 _ (hgi i) _ (kk_smooth i)).add
      (layer_contDiffOn2 _ hgc _ gamma_smooth)
  · intro x hx
    have hev : (fun x => f x - KWP7Ball459.newton f x) =ᶠ[𝓝 x] Bf f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hEq
    have hD : fderiv ℝ (Bf f) =ᶠ[𝓝 x] fun y =>
        (∑ i : Fin 3, -(L (gi f i) (fderiv ℝ (kk i)) y)) + -(L (gc f) (fderiv ℝ gamma) y) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (fun y hy =>
        ((HasFDerivAt.sum fun i _ => layer_hasFDerivAt' _ (hgi i) _ (kk_smooth i) y hy).add
          (layer_hasFDerivAt' _ hgc _ gamma_smooth y hy)).fderiv)
    have hD2 : HasFDerivAt (fun y =>
        (∑ i : Fin 3, -(L (gi f i) (fderiv ℝ (kk i)) y)) + -(L (gc f) (fderiv ℝ gamma) y))
        ((∑ i : Fin 3, L (gi f i) (fderiv ℝ (fderiv ℝ (kk i))) x) + L (gc f) (fderiv ℝ (fderiv ℝ gamma)) x) x :=
      (HasFDerivAt.sum fun i _ => layer_fderiv2 _ (hgi i) _ (kk_smooth i) x hx).add
        (layer_fderiv2 _ hgc _ gamma_smooth x hx)
    have hlap : KWP7Ball459.lap (fun x => f x - KWP7Ball459.newton f x) x = KWP7Ball459.lap (Bf f) x := by
      unfold KWP7Ball459.lap
      rw [(hev.fderiv).fderiv_eq]
    rw [hlap]
    unfold KWP7Ball459.lap
    rw [hD.fderiv_eq, hD2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin 3, ∑ j : Fin 3, L (gi f i) (fderiv ℝ (fderiv ℝ (kk i))) x
        (KWP7Ball459.axis j) (KWP7Ball459.axis j) = 0 := by
      intro i
      rw [layer_trace _ (hgi i) _ (kk_smooth i) x hx]
      simp [hDL i _ (sub_ne_zero_of_ball hx _)]
    have h2 : ∑ j : Fin 3, L (gc f) (fderiv ℝ (fderiv ℝ gamma)) x
        (KWP7Ball459.axis j) (KWP7Ball459.axis j) = 0 := by
      rw [layer_trace _ hgc _ gamma_smooth x hx]
      simp [gamma_lap_zero _ (sub_ne_zero_of_ball hx _)]
    simp [h1, h2]
end Harm666
