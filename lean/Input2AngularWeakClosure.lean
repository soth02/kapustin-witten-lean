import Input2AngularRadialTests
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

def left (T : Op) (G : K→L[ℂ] K) (Q : K≃ₗᵢ[ℂ]K) (M : ℝ→T.closure.domain→ₗ[ℂ]K)
    (φ : ℝ→ℂ) (v : T.closure.domain) (R : ℝ) : K :=
  G (deriv φ R • Q (v:K)+(φ R/(R:ℂ)) • Q (T.closure v))+(φ R/(R:ℂ)) • M R v

def right (T : Op) (Q : K≃ₗᵢ[ℂ]K) (φ : ℝ→ℂ) (v : T.closure.domain) (R : ℝ) : K :=
  φ R • Q (v:K)

theorem left_bound (T : Op) (G : K→L[ℂ] K) (Q : K≃ₗᵢ[ℂ]K) (M : ℝ→T.closure.domain→ₗ[ℂ]K)
    {φ : ℝ→ℂ} {R D δ : ℝ} (hD : 0≤D) (hd : ‖deriv φ R‖≤D) (hφ : ‖φ R/(R:ℂ)‖≤D)
    (v : T.closure.domain) (hm : ‖M R v‖≤δ*(‖T.closure v‖+‖(v:K)‖)) :
    ‖left T G Q M φ v R‖≤size T v*((‖G‖+δ)*D) := by
  apply (norm_add_le ..).trans
  have h1 := G.le_opNorm (deriv φ R • Q (v:K)+(φ R/(R:ℂ)) • Q (T.closure v))
  have h2 := norm_add_le (deriv φ R • Q (v:K)) ((φ R/(R:ℂ)) • Q (T.closure v))
  simp only [norm_smul,Q.norm_map] at h2 ⊢
  have hg := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg G))
  have ha := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg (v:K)))
    (mul_le_mul_of_nonneg_right hφ (norm_nonneg (T.closure v)))) (norm_nonneg G)
  have hb := (mul_le_mul_of_nonneg_right hφ (norm_nonneg (M R v))).trans (mul_le_mul_of_nonneg_left hm hD)
  dsimp only [size]
  nlinarith only [hg.trans ha,hb]

private theorem limit_of_bound {D H : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (A B M : D→ₗ[ℂ]H) {δ : ℝ}
    (hm : ∀ w, ‖M w‖≤δ*(‖A w‖+‖B w‖)) (v : D) (w : ℕ→D)
    (ha : Tendsto (fun n => A (w n)) atTop (𝓝 (A v)))
    (hb : Tendsto (fun n => B (w n)) atTop (𝓝 (B v))) :
    Tendsto (fun n => M (w n)) atTop (𝓝 (M v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd := ((ha.sub_const (A v)).norm.add ((hb.sub_const (B v)).norm)).const_mul δ
  have h (n : ℕ) : ‖M (w n)-M v‖≤δ*(‖A (w n)-A v‖+‖B (w n)-B v‖) := by
    simpa only [map_sub] using hm (w n-v)
  exact squeeze_zero (fun _ => norm_nonneg _) h
    (by simpa only [sub_self,norm_zero,add_zero,mul_zero] using hd)

theorem M_limit (T : Op) {M : T.closure.domain→ₗ[ℂ]K} {δ : ℝ}
    (hm : ∀ v, ‖M v‖≤δ*(‖T.closure v‖+‖(v:K)‖)) (v : T.closure.domain) (w : ℕ→T.closure.domain)
    (hv : Tendsto (fun n => (w n:K)) atTop (𝓝 (v:K)))
    (hB : Tendsto (fun n => T.closure (w n)) atTop (𝓝 (T.closure v))) :
    Tendsto (fun n => M (w n)) atTop (𝓝 (M v)) :=
  limit_of_bound T.closure.toFun T.closure.domain.subtype M hm v w hB hv

/-- Both integrable tested pairings and their equality extend from core tests to every
angular closure-domain test. No continuity of the state or pointwise domain membership is used. -/
theorem weak_from_core (T : Op) (hT : T.IsClosable) (G : K→L[ℂ]K) (Q : K≃ₗᵢ[ℂ]K)
    (ρ δ : ℝ) (M : ℝ→T.closure.domain→ₗ[ℂ]K)
    (hMb : ∀ R ∈ Ioo 0 ρ, ∀ v, ‖M R v‖≤δ*(‖T.closure v‖+‖(v:K)‖))
    (u f : ℝ→K) (hu : MemLp u 2 (volume.restrict (Ioo 0 ρ))) (hf : MemLp f 2 (volume.restrict (Ioo 0 ρ)))
    (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hS : tsupport φ⊆Ioo 0 ρ)
    (hcore : ∀ w : T.domain,
      IntegrableOn (fun R => ⟪left T G Q M φ (⟨w,T.le_closure.1 w.2⟩ : T.closure.domain) R,u R⟫_ℂ) (Ioo 0 ρ) ∧
      IntegrableOn (fun R => ⟪right T Q φ (⟨w,T.le_closure.1 w.2⟩ : T.closure.domain) R,f R⟫_ℂ) (Ioo 0 ρ) ∧
      ∫ R in Ioo 0 ρ, ⟪left T G Q M φ (⟨w,T.le_closure.1 w.2⟩ : T.closure.domain) R,u R⟫_ℂ =
        ∫ R in Ioo 0 ρ, ⟪right T Q φ (⟨w,T.le_closure.1 w.2⟩ : T.closure.domain) R,f R⟫_ℂ) :
    ∀ v : T.closure.domain,
      IntegrableOn (fun R => ⟪left T G Q M φ v R,u R⟫_ℂ) (Ioo 0 ρ) ∧
      IntegrableOn (fun R => ⟪right T Q φ v R,f R⟫_ℂ) (Ioo 0 ρ) ∧
      ∫ R in Ioo 0 ρ, ⟪left T G Q M φ v R,u R⟫_ℂ =
        ∫ R in Ioo 0 ρ, ⟪right T Q φ v R,f R⟫_ℂ := by
  intro v
  let μ := (volume : Measure ℝ).restrict (Ioo 0 ρ)
  have hin : ∀ᵐ R ∂μ, R∈Ioo 0 ρ := ae_restrict_mem measurableSet_Ioo
  letI : IsFiniteMeasure μ := ⟨by simp only [μ,Measure.restrict_apply_univ,Real.volume_Ioo];exact ENNReal.ofReal_lt_top⟩
  obtain ⟨w,hw,hb⟩ := graph_approx T hT v
  let z := fun n => (⟨w n,T.le_closure.1 (w n).2⟩ : T.closure.domain)
  have hv : Tendsto (fun n => (z n:K)) atTop (𝓝 (v:K)) := hw
  have hB : Tendsto (fun n => T.closure (z n)) atTop (𝓝 (T.closure v)) := by simpa only [z,core_action] using hb
  have hs : Tendsto (fun n => size T (z n)) atTop (𝓝 (size T v)) := hv.norm.add hB.norm
  obtain ⟨D,hD,hd⟩ := scalar_bounds ρ φ hp hc hS
  let L := (‖G‖+δ)*D
  have huI : Integrable (fun R => L*‖u R‖) μ := (hu.integrable (by norm_num)).norm.const_mul _
  have hfI : Integrable (fun R => D*‖f R‖) μ := (hf.integrable (by norm_num)).norm.const_mul _
  have ea : ∀ᵐ R ∂μ, Tendsto (fun n => ⟪left T G Q M φ (z n) R,u R⟫_ℂ)
      atTop (𝓝 ⟪left T G Q M φ v R,u R⟫_ℂ) := by
    filter_upwards [hin] with R hR
    have hG := G.continuous.continuousAt.tendsto.comp (((Q.continuous.continuousAt.tendsto.comp hv).const_smul (deriv φ R)).add
      ((Q.continuous.continuousAt.tendsto.comp hB).const_smul (φ R/(R:ℂ))))
    have hM := (M_limit T (hMb R hR) v z hv hB).const_smul (φ R/(R:ℂ))
    exact (hG.add hM).inner tendsto_const_nhds
  have eb : ∀ᵐ R ∂μ, Tendsto (fun n => ⟪right T Q φ (z n) R,f R⟫_ℂ) atTop (𝓝 ⟪right T Q φ v R,f R⟫_ℂ) :=
    .of_forall (fun R => ((Q.continuous.continuousAt.tendsto.comp hv).const_smul (φ R)).inner tendsto_const_nhds)
  obtain ⟨i1,l1⟩ := paired_limit T ρ μ (fun t R => ⟪left T G Q M φ t R,u R⟫_ℂ) _ huI
    (fun t => hin.mono (fun R hR => by
      have h := (norm_inner_le_norm (𝕜:=ℂ) (left T G Q M φ t R) (u R)).trans
        (mul_le_mul_of_nonneg_right (left_bound T G Q M hD (hd R).1 (hd R).2.1 t (hMb R hR t)) (norm_nonneg _))
      simpa only [mul_assoc,L] using h))
    v z hs ea (fun n => (hcore (w n)).1)
  obtain ⟨i2,l2⟩ := paired_limit T ρ μ (fun t R => ⟪right T Q φ t R,f R⟫_ℂ) _ hfI
    (fun t => .of_forall (fun R => by
      apply (norm_inner_le_norm (𝕜:=ℂ) ..).trans
      simp only [right,norm_smul,Q.norm_map,size]
      have a := mul_le_mul_of_nonneg_right ((hd R).2.2) (norm_nonneg (t:K))
      have b := mul_le_mul_of_nonneg_right a (norm_nonneg (f R))
      nlinarith only [b,mul_nonneg (mul_nonneg (norm_nonneg (T.closure t)) hD) (norm_nonneg (f R))]))
    v z hs eb (fun n => (hcore (w n)).2.1)
  exact ⟨i1,i2,tendsto_nhds_unique (l1.congr (fun n => (hcore (w n)).2.2)) l2⟩
end Input2AngularGraph
