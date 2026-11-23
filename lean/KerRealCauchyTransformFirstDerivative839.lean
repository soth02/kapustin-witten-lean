import KerRealCauchyTransformIntegrable837
import Mathlib.Analysis.Calculus.ParametricIntegral
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KerRealCauchyTransformFirstDerivative839

/-- Translation acts only on the parameter, never on the singular kernel. -/
theorem shifted_fderiv (q : ℂ × ℝ → ℂ) (u : ℂ × ℝ) (v : ℂ) :
    fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u =
      fderiv ℝ q (u.1-v,u.2) := by
  have he : (fun x : ℂ × ℝ => q (x.1-v,x.2)) = (fun x => q (x-(v,0))) := by
    funext x
    congr 1
    ext <;> simp
  rw [he, fderiv_comp_sub]
  congr 1
  ext <;> simp

/-- A strict exterior margin supplies an open zero neighborhood. -/
theorem fderiv_zero_exterior (J : Set ℝ) (hJ : IsOpen J)
    (q : ℂ × ℝ → ℂ) (A : ℝ)
    (hs : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (u : ℂ × ℝ) (hu : u.2 ∈ J) (hw : A < ‖u.1‖) :
    fderiv ℝ q u = 0 := by
  have ho : IsOpen {x : ℂ × ℝ | A < ‖x.1‖ ∧ x.2 ∈ J} :=
    (isOpen_lt continuous_const continuous_fst.norm).inter (hJ.preimage continuous_snd)
  have he : q =ᶠ[𝓝 u] (fun _ => (0 : ℂ)) := by
    filter_upwards [ho.mem_nhds ⟨hw, hu⟩] with x hx
    exact hs x.1 x.2 hx.2 hx.1.le
  simpa only [fderiv_const] using he.fderiv_eq (𝕜 := ℝ)

/-- Compactness plus exterior locality bounds the full operator norm. -/
theorem uniform_fderiv_bound (J : Set ℝ) (hJ : IsOpen J)
    (q : ℂ × ℝ → ℂ) (A : ℝ)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {u : ℂ × ℝ | u.2 ∈ J})
    (hs : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (t δ : ℝ) (hδ : Metric.closedBall t δ ⊆ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ∀ s ∈ Metric.closedBall t δ,
      ‖fderiv ℝ q (w,s)‖ ≤ C := by
  have hc := hq.continuousOn_fderiv_of_isOpen (hJ.preimage continuous_snd) (by simp)
  have hk := (isCompact_closedBall (0 : ℂ) (A+1)).prod (isCompact_closedBall t δ)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (hc.mono (by intro u hu; exact hδ hu.2))
  refine ⟨max C 0, le_max_right _ _, fun w s hs' => ?_⟩
  by_cases hw : ‖w‖ ≤ A+1
  · exact (hC (w,s) ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hw, hs'⟩).trans
      (le_max_left _ _)
  · rw [fderiv_zero_exterior J hJ q A hs (w,s) (hδ hs') (by dsimp; linarith), norm_zero]
    exact le_max_right _ _

/-- For a fixed height the translated derivative is continuous in v. -/
theorem continuous_shifted_fderiv (J : Set ℝ) (hJ : IsOpen J)
    (q : ℂ × ℝ → ℂ)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {u : ℂ × ℝ | u.2 ∈ J})
    (u : ℂ × ℝ) (hu : u.2 ∈ J) :
    Continuous (fun v : ℂ => fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u) := by
  simp_rw [shifted_fderiv]
  apply continuous_iff_continuousOn_univ.mpr
  exact (hq.continuousOn_fderiv_of_isOpen (hJ.preimage continuous_snd) (by simp)).comp
    ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
    (fun _ _ => hu)


theorem hasFDerivAt_cauchy_transform
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ)
    (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {u : ℂ × ℝ | u.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (p : ℂ × ℝ) (hp : p.2 ∈ J) :
    Integrable (fun v : ℂ => ((Real.pi : ℂ)⁻¹ * v⁻¹) •
      (fderiv ℝ (fun u : ℂ × ℝ => q (u.1-v,u.2)) p)) volume ∧
    HasFDerivAt
      (fun u : ℂ × ℝ => ∫ v : ℂ,
        (Real.pi : ℂ)⁻¹ * v⁻¹ * q (u.1-v,u.2))
      (∫ v : ℂ, ((Real.pi : ℂ)⁻¹ * v⁻¹) •
        (fderiv ℝ (fun u : ℂ × ℝ => q (u.1-v,u.2)) p)) p := by
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hp)
  let δ := r/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hclosed : Metric.closedBall p.2 δ ⊆ J := by
    intro s hs
    apply hrJ
    rw [Metric.mem_ball]
    have := Metric.mem_closedBall.mp hs
    dsimp [δ] at this
    linarith
  obtain ⟨C, hC, hbound⟩ := uniform_fderiv_bound J hJ q A hq hsupp p.2 δ hclosed
  let B := ‖p.1‖ + δ + A + 2
  have hB : 0 < B := by dsimp [B]; have := norm_nonneg p.1; linarith
  let k : ℂ → ℂ := fun v => (Real.pi : ℂ)⁻¹ * v⁻¹
  let D : (ℂ × ℝ) → ℂ → (ℂ × ℝ) →L[ℝ] ℂ :=
    fun u v => k v • fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u
  let b : ℂ → ℝ := (Metric.ball (0 : ℂ) B).indicator (fun v => ‖k v‖ * C)
  have hu_coords : ∀ u ∈ Metric.ball p δ,
      dist u.1 p.1 < δ ∧ dist u.2 p.2 < δ := by
    intro u hu
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hu
  have hu_height : ∀ u ∈ Metric.ball p δ, u.2 ∈ Metric.closedBall p.2 δ := by
    intro u hu
    exact Metric.mem_closedBall.mpr (hu_coords u hu).2.le
  have hmeas : ∀ᶠ u in 𝓝 p,
      AEStronglyMeasurable (fun v : ℂ => k v * q (u.1-v,u.2)) volume := by
    filter_upwards [Metric.ball_mem_nhds p hδ] with u hu
    exact (KerRealCauchyTransformIntegrable837.cauchy_transform_integrable
      J hJ q A hA hq hsupp u.1 u.2 (hclosed (hu_height u hu))).aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (D p) volume := by
    exact ((measurable_const.mul measurable_inv).aestronglyMeasurable).smul
      (continuous_shifted_fderiv J hJ q hq p hp).aestronglyMeasurable
  have hbint : Integrable b volume := by
    have hk : IntegrableOn (fun v : ℂ => k v) (Metric.ball 0 B) volume := by
      have hi := KerRealLocal820KernelIntegral835.inverse_integrableOn_ball 0 B hB
      simpa only [sub_zero] using hi.const_mul ((Real.pi : ℂ)⁻¹)
    have hi : IntegrableOn (fun v : ℂ => ‖k v‖ * C) (Metric.ball 0 B) volume :=
      hk.norm.mul_const C
    exact hi.integrable_indicator measurableSet_ball
  have hDbound : ∀ v : ℂ, ∀ u ∈ Metric.ball p δ, ‖D u v‖ ≤ b v := by
    intro v u hu
    by_cases hv : v ∈ Metric.ball (0 : ℂ) B
    · rw [show b v = ‖k v‖ * C from indicator_of_mem hv _]
      calc
        ‖D u v‖ ≤ ‖k v‖ * ‖fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u‖ :=
          ContinuousLinearMap.opNorm_smul_le (k v)
            (fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u)
        _ ≤ ‖k v‖ * C := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [shifted_fderiv]
          exact hbound (u.1-v) u.2 (hu_height u hu)
    · have hv' : B ≤ ‖v‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hv
      have hua : ‖u.1‖ ≤ ‖p.1‖ + δ := by
        have hd := (hu_coords u hu).1
        rw [dist_eq_norm] at hd
        calc
          ‖u.1‖ = ‖(u.1-p.1)+p.1‖ := by congr 1; abel
          _ ≤ ‖u.1-p.1‖ + ‖p.1‖ := norm_add_le _ _
          _ ≤ ‖p.1‖ + δ := by linarith
      have htri : ‖v‖ ≤ ‖u.1‖ + ‖u.1-v‖ := by
        calc
          ‖v‖ = ‖u.1-(u.1-v)‖ := by congr 1; ring
          _ ≤ ‖u.1‖ + ‖u.1-v‖ := norm_sub_le _ _
      have hext : A < ‖u.1-v‖ := by dsimp [B] at hv'; linarith
      have hz : fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u = 0 := by
        rw [shifted_fderiv]
        exact fderiv_zero_exterior J hJ q A hsupp (u.1-v,u.2)
          (hclosed (hu_height u hu)) hext
      have hzero : D u v = 0 := by
        change k v • fderiv ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u = 0
        rw [hz]
        apply ContinuousLinearMap.ext
        intro x
        change k v * (0 : ℂ) = 0
        exact mul_zero _
      rw [hzero, norm_zero]
      simp only [b, indicator_of_not_mem hv, le_refl]
  have hdiff : ∀ v : ℂ, ∀ u ∈ Metric.ball p δ,
      HasFDerivAt (fun x : ℂ × ℝ => k v * q (x.1-v,x.2)) (D u v) u := by
    intro v u hu
    have hqd : DifferentiableAt ℝ q (u.1-v,u.2) :=
      (hq.differentiableOn (by simp) (u.1-v,u.2) (hclosed (hu_height u hu))).differentiableAt
        ((hJ.preimage continuous_snd).mem_nhds (hclosed (hu_height u hu)))
    have hshift : DifferentiableAt ℝ (fun x : ℂ × ℝ => q (x.1-v,x.2)) u := by
      have he : (fun x : ℂ × ℝ => q (x.1-v,x.2)) = (fun x => q (x-(v,0))) := by
        funext x; congr 1; ext <;> simp
      rw [he]
      apply (differentiableAt_comp_sub (v,(0 : ℝ))).mpr
      have he : u-(v,(0 : ℝ)) = (u.1-v,u.2) := by ext <;> simp
      rw [he]
      exact hqd
    simpa only [D, smul_eq_mul] using hshift.hasFDerivAt.const_smul (k v)
  have hint := KerRealCauchyTransformIntegrable837.cauchy_transform_integrable
    J hJ q A hA hq hsupp p.1 p.2 hp
  refine ⟨hbint.mono' hDmeas (Eventually.of_forall fun v =>
    hDbound v p (Metric.mem_ball_self hδ)), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hδ hmeas hint hDmeas
    (Eventually.of_forall hDbound) hbint (Eventually.of_forall hdiff)

end KerRealCauchyTransformFirstDerivative839
