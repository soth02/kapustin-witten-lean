import NewtonCancellationPair

/-! The literal cutoff Holder increment used in the localized scalar
Hessian identity. The source has no assumed regularity outside the box. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonCancellation
open KWNewtonKernel MeasureTheory Set Filter
open KWA3ScalarRescaleDefs (hessian)
open scoped Topology

theorem cutoff_increment_data (R B F : ℝ) (hB : 0≤B) (_hF : 0≤F)
    (b g : Spatial→ℝ) (hb : AEStronglyMeasurable b volume)
    (hbs : tsupport b⊆scalarBox R) (hbb : ∀x∈scalarBox R,|b x|≤B)
    (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R)))
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) :
    AEStronglyMeasurable (fun x=>b x*(g x-g 0)) (volume.restrict (scalarBox R)) ∧
      (∀x∈scalarBox R,|b x*(g x-g 0)-b 0*(g 0-g 0)|≤(B*F)*‖x‖^(1/3:ℝ)) ∧
      ∀epsilon : ℝ,∀i j : Fin 3,
        hessianIncrement epsilon R (fun x=>b x*(g x-g 0)) i j=
          (fun x=>hessian (newton epsilon) x i j*b x*(g x-g 0)) := by
  refine ⟨hb.restrict.mul (hg.sub aestronglyMeasurable_const),?_,?_⟩
  · intro x hx
    simp only [sub_self,mul_zero,sub_zero,abs_mul]
    calc
      _ ≤ B*(F*‖x‖^(1/3:ℝ)) := mul_le_mul (hbb x hx) (hh x hx) (abs_nonneg _) hB
      _ = _ := by ring
  · intro epsilon i j
    funext x
    by_cases hx : x∈scalarBox R
    · simp [hessianIncrement,increment,hx,mul_assoc]
    · have hbzero : b x=0 := by
        by_contra hn
        exact hx (hbs (subset_tsupport b hn))
      simp [hessianIncrement,increment,hx,hbzero]

theorem cutoff_hessian_increment (R B F : ℝ) (hR : 0≤R) (hB : 0≤B) (hF : 0≤F)
    (b g : Spatial→ℝ) (hb : AEStronglyMeasurable b volume)
    (hbs : tsupport b⊆scalarBox R) (hbb : ∀x∈scalarBox R,|b x|≤B)
    (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R)))
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (i j : Fin 3) :
    (∀epsilon : ℝ, Integrable (fun x=>hessian (newton epsilon) x i j*b x*(g x-g 0)) ∧
      |∫x : Spatial,hessian (newton epsilon) x i j*b x*(g x-g 0)|≤
        23328*(B*F)*R^(1/3:ℝ)) ∧
      Tendsto (fun epsilon : ℝ=>∫x : Spatial,hessian (newton epsilon) x i j*b x*(g x-g 0))
        (𝓝 0) (𝓝 (∫x : Spatial,hessian (newton 0) x i j*b x*(g x-g 0))) := by
  obtain ⟨hm,hhm,he⟩ := cutoff_increment_data R B F hB hF b g hb hbs hbb hg hh
  constructor
  · intro epsilon
    rw [←he epsilon i j]
    exact ⟨hessian_increment_integrable epsilon R (B*F) (mul_nonneg hB hF) _ hm hhm i j,
      hessian_increment_integral_bound epsilon R (B*F) hR (mul_nonneg hB hF) _ hm hhm i j⟩
  · have ht := hessian_increment_tendsto_zero R (B*F) (mul_nonneg hB hF) _ hm hhm i j
    simp_rw [he] at ht
    exact ht

end KWNewtonCancellation
