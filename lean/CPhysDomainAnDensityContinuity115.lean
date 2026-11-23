import CPhysDomainInteriorSmooth106

set_option autoImplicit false
namespace CPhysDomainAnDensityContinuity115
theorem domain_anDensity_continuousOn_interior
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ContinuousOn (fun h : ℝ => KWCPhys363.AnDensity n g h)
      (Set.Ioo (0 : ℝ) 1) := by
  classical
  -- accepted DPC supplier: smoothness of the zero extension on the open interval
  have hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (KWCPhys363.extend g) (Set.Ioo 0 1) :=
    CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  have hE : ContinuousOn (KWCPhys363.extend g) (Set.Ioo 0 1) := hs.continuousOn
  -- coordinatewise derivative continuity
  have hD : ContinuousOn (KWCPhys363.heightDeriv g) (Set.Ioo 0 1) := by
    apply continuousOn_pi.mpr
    intro k
    have hk : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => KWCPhys363.extend g x k) (Set.Ioo 0 1) := contDiffOn_pi.mp hs k
    have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    exact hk.continuousOn_deriv_of_isOpen isOpen_Ioo h1
  -- square of a continuous C24-valued map is continuous
  have hSq : ∀ f : ℝ → KWCPhys363.C24, ContinuousOn f (Set.Ioo 0 1) →
      ContinuousOn (fun h => KWCPhys363.square (f h)) (Set.Ioo 0 1) := by
    intro f hf
    unfold KWCPhys363.square
    apply continuousOn_finset_sum
    intro k _
    exact (((continuous_apply k).comp_continuousOn hf).norm).pow 2
  -- the angular term
  have hmv : Continuous (KWCPhys363.mv KWCPhys363.G) := by
    unfold KWCPhys363.mv
    fun_prop
  have hA : ContinuousOn (KWCPhys363.angular n g) (Set.Ioo 0 1) := by
    unfold KWCPhys363.angular
    apply continuousOn_pi.mpr
    intro k
    exact (continuousOn_const.mul ((continuous_apply k).comp_continuousOn hE)).add
      ((continuous_apply k).comp_continuousOn (hmv.comp_continuousOn hE))
  have hp : ContinuousOn KWCPhys363.p (Set.Ioo 0 1) := by
    unfold KWCPhys363.p
    fun_prop
  have hp0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, KWCPhys363.p x ≠ 0 := by
    intro x hx
    unfold KWCPhys363.p
    have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    linarith
  have hh0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ^ 2 ≠ 0 := by
    intro x hx
    exact pow_ne_zero 2 (ne_of_gt hx.1)
  unfold KWCPhys363.AnDensity
  refine (((hSq _ hE).div_const 4).add (hp.mul (hSq _ hD))).add
    ((hSq _ hA).div hp hp0) |>.add ?_
  exact (hSq _ hE).div (continuousOn_id.pow 2) hh0
end CPhysDomainAnDensityContinuity115
