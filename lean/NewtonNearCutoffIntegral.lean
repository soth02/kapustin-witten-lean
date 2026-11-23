import NewtonNearCutoffGeometry
import NewtonHolderPair

/-! The two near integrals have their actual h^(1/3) bound. Both use the same
cutoff and the common radius 13h, with h the distance between the centers. -/
noncomputable section
set_option autoImplicit false
namespace KWNewtonNearCutoff
open KWA3ScalarRescaleDefs KWNewtonHolderPair MeasureTheory Set Metric

def nearConstant (D : ℝ) : ℝ := 46656*D^2*(13:ℝ)^(1/3:ℝ)

theorem near_constant_nonneg (D : ℝ) : 0≤nearConstant D := by
  unfold nearConstant
  positivity

theorem actual_near_pair_integrals (epsilon : ℝ) (he : epsilon≠0)
    (chi g : Spatial→ℝ) (hc : Continuous chi) (hg : Continuous g)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (D F : ℝ) (hD : 0≤D) (hF : 0≤F) (hcb : ∀u,|chi u|≤D)
    (hgh : ∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))
    (x y : Spatial) (hxy : 0<dist x y) (i j : Fin 3) :
    Integrable (fun z=>nearCutoff chi x y z*sourcePair epsilon chi g x i j z) ∧
    Integrable (fun z=>nearCutoff chi x y z*sourcePair epsilon chi g y i j z) ∧
    |∫z,nearCutoff chi x y z*sourcePair epsilon chi g x i j z|+
      |∫z,nearCutoff chi x y z*sourcePair epsilon chi g y i j z|≤
        nearConstant D*F*(dist x y)^(1/3:ℝ) := by
  have hb := near_cutoff_continuous chi hc x y
  have hbb := near_cutoff_bound chi D hcb x y
  have hx := source_near_integral epsilon he chi g (nearCutoff chi x y)
    hc hg hb D F D (13*dist x y) hD hF hD (by positivity) hcb hbb hgh x
    (near_cutoff_support_x chi hs x y hxy) i j
  have hy := source_near_integral epsilon he chi g (nearCutoff chi x y)
    hc hg hb D F D (13*dist x y) hD hF hD (by positivity) hcb hbb hgh y
    (fun z hz=>(near_cutoff_support_y chi hs x y hxy z hz).trans (by linarith)) i j
  refine ⟨hx.1,hy.1,?_⟩
  have h := add_le_add hx.2 hy.2
  apply h.trans_eq
  rw [Real.mul_rpow (by norm_num : 0≤(13:ℝ)) hxy.le]
  unfold nearConstant
  ring

theorem actual_near_pair_difference (epsilon : ℝ) (he : epsilon≠0)
    (chi g : Spatial→ℝ) (hc : Continuous chi) (hg : Continuous g)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (D F : ℝ) (hD : 0≤D) (hF : 0≤F) (hcb : ∀u,|chi u|≤D)
    (hgh : ∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))
    (x y : Spatial) (hxy : 0<dist x y) (i j : Fin 3) :
    |∫z,nearCutoff chi x y z*
      (sourcePair epsilon chi g x i j z-sourcePair epsilon chi g y i j z)|≤
        nearConstant D*F*(dist x y)^(1/3:ℝ) := by
  obtain ⟨hx,hy,hb⟩ := actual_near_pair_integrals epsilon he chi g hc hg hs
    D F hD hF hcb hgh x y hxy i j
  simp_rw [mul_sub]
  rw [integral_sub hx hy]
  exact (abs_sub _ _).trans hb

end KWNewtonNearCutoff
