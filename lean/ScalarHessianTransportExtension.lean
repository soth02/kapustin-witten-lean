import ScalarHessianTransportGeometry

/-! A fixed compact cutoff extends the local scalar source without using its
arbitrary values or regularity outside the original cube. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianTransport
open KWA3ScalarRescaleDefs KWScalarHessianConsumer
open KWA3ScalarForcingHolder (scalarBall)
open Set Metric
open scoped ContDiff

theorem cutoff_zero_outside (psi : Spatial→ℝ) (hs : tsupport psi⊆scalarBall)
    (x : Spatial) (hx : x∉scalarBall) : psi x=0 := by
  by_contra h
  exact hx (hs (subset_tsupport psi h))

theorem cutoff_extension_value (psi : Spatial→ℝ) (hs : tsupport psi⊆scalarBall)
    (D : ℝ) (hD : 0≤D) (hpsi : ∀x,|psi x|≤D)
    (g : Spatial→ℝ) (F : ℝ) (hF : 0≤F)
    (hg : ∀x∈scalarBall,|g x|≤F) : ∀x,|psi x*g x|≤D*F := by
  intro x
  by_cases hx : x∈scalarBall
  · rw [abs_mul]
    exact mul_le_mul (hpsi x) (hg x hx) (abs_nonneg _) hD
  · rw [cutoff_zero_outside psi hs x hx,zero_mul,abs_zero]
    exact mul_nonneg hD hF

theorem cutoff_extension_difference (psi : Spatial→ℝ)
    (hs : tsupport psi⊆scalarBall) (D L : ℝ) (hD : 0≤D) (hL : 0≤L)
    (hpsi : ∀x,|psi x|≤D) (hLip : ∀x y,|psi x-psi y|≤L*dist x y)
    (g : Spatial→ℝ) (F : ℝ) (hF : 0≤F)
    (hg : ∀x∈scalarBall,|g x|≤F)
    (hH : ∀x∈scalarBall,∀y∈scalarBall,|g x-g y|≤F*(dist x y)^(1/3:ℝ))
    (x y : Spatial) :
    |psi x*g x-psi y*g y|≤(D*F)*(dist x y)^(1/3:ℝ)+(L*F)*dist x y := by
  have hp : 0≤(D*F)*(dist x y)^(1/3:ℝ) := by positivity
  have hside (x y : Spatial) (hx : x∈scalarBall) (hy : y∉scalarBall) :
      |psi x*g x-psi y*g y|≤(L*F)*dist x y := by
    have hz := cutoff_zero_outside psi hs y hy
    have hb := hLip x y
    rw [hz,sub_zero] at hb
    rw [hz,zero_mul,sub_zero,abs_mul]
    calc
      _ ≤(L*dist x y)*F := mul_le_mul hb (hg x hx) (abs_nonneg _) (by positivity)
      _ =(L*F)*dist x y := by ring
  by_cases hx : x∈scalarBall
  · by_cases hy : y∈scalarBall
    · calc
        _ = |psi x*(g x-g y)+(psi x-psi y)*g y| := by congr 1; ring
        _ ≤ |psi x*(g x-g y)|+|(psi x-psi y)*g y| := abs_add _ _
        _ ≤D*(F*(dist x y)^(1/3:ℝ))+(L*dist x y)*F := by
          rw [abs_mul,abs_mul]
          exact add_le_add
            (mul_le_mul (hpsi x) (hH x hx y hy) (abs_nonneg _) hD)
            (mul_le_mul (hLip x y) (hg y hy) (abs_nonneg _) (by positivity))
        _ = _ := by ring
    · exact (hside x y hx hy).trans (le_add_of_nonneg_left hp)
  · by_cases hy : y∈scalarBall
    · have h := hside y x hy hx
      rw [abs_sub_comm,dist_comm] at h
      exact h.trans (le_add_of_nonneg_left hp)
    · rw [cutoff_zero_outside psi hs x hx,cutoff_zero_outside psi hs y hy]
      simp only [zero_mul,sub_self,abs_zero]
      positivity

theorem cutoff_extension_holder (psi : Spatial→ℝ)
    (hs : tsupport psi⊆scalarBall) (D L : ℝ) (hD : 0≤D) (hL : 0≤L)
    (hpsi : ∀x,|psi x|≤D) (hLip : ∀x y,|psi x-psi y|≤L*dist x y)
    (g : Spatial→ℝ) (F : ℝ) (hF : 0≤F)
    (hg : ∀x∈scalarBall,|g x|≤F)
    (hH : ∀x∈scalarBall,∀y∈scalarBall,|g x-g y|≤F*(dist x y)^(1/3:ℝ)) :
    ∀x y,|psi x*g x-psi y*g y|≤((2*D+L)*F)*(dist x y)^(1/3:ℝ) := by
  intro x y
  by_cases hd : dist x y≤1
  · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd (by norm_num : (1/3:ℝ)≤1)
    have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hL hF)
    have hn : 0≤D*F*(dist x y)^(1/3:ℝ) := by positivity
    have h := cutoff_extension_difference psi hs D L hD hL hpsi hLip g F hF hg hH x y
    nlinarith
  · have hd' : 1≤dist x y := le_of_lt (lt_of_not_ge hd)
    have hp : 1≤(dist x y)^(1/3:ℝ) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) hd' (by norm_num : (0:ℝ)≤1/3)
    have hb := cutoff_extension_value psi hs D hD hpsi g F hF hg
    have h := (abs_sub (psi x*g x) (psi y*g y)).trans (add_le_add (hb x) (hb y))
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*D*F)
    have hn : 0≤L*F*(dist x y)^(1/3:ℝ) := by positivity
    nlinarith

/-- The fixed cutoff determines both constants before the local scalar and
its bound. The source can be arbitrary outside scalarBall. -/
theorem fixed_cutoff_extension (psi : Spatial→ℝ)
    (hp : ContDiff ℝ (∞ : WithTop ℕ∞) psi) (hpc : HasCompactSupport psi)
    (hs : tsupport psi⊆scalarBall) :
    ∃ D C : ℝ,0≤D ∧ 0≤C ∧ (∀x,|psi x|≤D) ∧ ∀g : Spatial→ℝ,∀F : ℝ,0≤F →
      (∀x∈scalarBall,|g x|≤F) →
      (∀x∈scalarBall,∀y∈scalarBall,|g x-g y|≤F*(dist x y)^(1/3:ℝ)) →
      (∀x,|psi x*g x|≤D*F) ∧
      (∀x y,|psi x*g x-psi y*g y|≤(C*F)*(dist x y)^(1/3:ℝ)) := by
  obtain ⟨D,hD,hDb⟩ := KWNewtonKernel.compact_test_bound psi hp.continuous hpc
  obtain ⟨B,hB,hG,_hH⟩ := cutoff_jet_bound psi hp hpc
  have hLip : ∀x y,|psi x-psi y|≤(3*B)*dist x y := by
    have h := KWA3ScalarFirstJetLipschitz.lipschitz_of_basis_derivatives univ convex_univ
      psi B hB (fun x _=>hp.differentiable (by simp) x) (by
        intro x _ i
        rw [←KWA3ScalarFirstJetLipschitz.spatialDeriv_eq_fderiv
          (hp.differentiable (by simp) x) i]
        exact hG x i)
    exact fun x y=>h x (mem_univ x) y (mem_univ y)
  refine ⟨D,2*D+3*B,hD,by positivity,hDb,?_⟩
  intro g F hF hg hH
  exact ⟨cutoff_extension_value psi hs D hD hDb g F hF hg,
    cutoff_extension_holder psi hs D (3*B) hD (by positivity) hDb hLip g F hF hg hH⟩

theorem cutoff_extension_eq (psi g : Spatial→ℝ)
    (hOne : ∀x∈ball (0:Spatial) (3/16),psi x=1) :
    EqOn (fun x=>psi x*g x) g (ball (0:Spatial) (3/16)) := by
  intro x hx
  change psi x*g x=g x
  rw [hOne x hx,one_mul]

end KWScalarHessianTransport
