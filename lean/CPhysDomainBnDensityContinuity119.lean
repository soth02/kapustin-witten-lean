import CPhysDomainInteriorSmooth106

set_option autoImplicit false
namespace CPhysDomainBnDensityContinuity119
theorem domain_bnDensity_continuousOn_interior
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ContinuousOn
      (fun h : ℝ =>
        KWCPhys363.square
          (KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h))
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
  -- a matrix-vector product with entrywise continuous matrix and continuous vector
  have hMV : ∀ (B : ℝ → KWCPhys363.Mat24) (v : ℝ → KWCPhys363.C24),
      (∀ i k, ContinuousOn (fun h => B h i k) (Set.Ioo 0 1)) →
      ContinuousOn v (Set.Ioo 0 1) →
      ContinuousOn (fun h => KWCPhys363.mv (B h) (v h)) (Set.Ioo 0 1) := by
    intro B v hB hv
    unfold KWCPhys363.mv
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_finset_sum
    intro k _
    exact (Complex.continuous_ofReal.comp_continuousOn (hB i k)).mul
      ((continuous_apply k).comp_continuousOn hv)
  -- scalar coefficients on the open interval
  have hp : ContinuousOn KWCPhys363.p (Set.Ioo 0 1) := by
    unfold KWCPhys363.p
    fun_prop
  have hsC : Continuous KWCPhys363.s := by
    unfold KWCPhys363.s KWCPhys363.p
    exact Real.continuous_sqrt.comp (by fun_prop)
  have hsc : ContinuousOn KWCPhys363.s (Set.Ioo 0 1) := hsC.continuousOn
  have hs0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, KWCPhys363.s x ≠ 0 := by
    intro x hx
    unfold KWCPhys363.s KWCPhys363.p
    have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    exact ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hq : ContinuousOn KWCPhys363.q (Set.Ioo 0 1) := by
    unfold KWCPhys363.q
    fun_prop
  have hq0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, KWCPhys363.q x ≠ 0 := by
    intro x hx
    unfold KWCPhys363.q
    have : (0 : ℝ) ≤ x ^ 2 / 3 := by positivity
    linarith
  have hhq0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x * KWCPhys363.q x ≠ 0 := by
    intro x hx
    exact mul_ne_zero (ne_of_gt hx.1) (hq0 x hx)
  have hhq : ContinuousOn (fun x : ℝ => x * KWCPhys363.q x) (Set.Ioo 0 1) :=
    continuousOn_id.mul hq
  have ha : ContinuousOn KWCPhys363.a (Set.Ioo 0 1) := by
    unfold KWCPhys363.a
    exact (continuousOn_const.mul hp).div hq hq0
  -- entrywise continuity of the literal matrices
  have hM : ∀ i k, ContinuousOn (fun h => (KWCPhys363.M h).transpose i k) (Set.Ioo 0 1) := by
    intro i k
    simp only [Matrix.transpose_apply, KWCPhys363.M, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact (continuousOn_id.mul continuousOn_const).add (hsc.mul continuousOn_const)
  have hAm : ∀ i k, ContinuousOn (fun h => KWCPhys363.A h i k) (Set.Ioo 0 1) := by
    intro i k
    simp only [KWCPhys363.A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hp.mul continuousOn_const).sub ((continuousOn_id.mul hsc).mul continuousOn_const)
  have hCm : ∀ i k, ContinuousOn (fun h => KWCPhys363.C h i k) (Set.Ioo 0 1) := by
    intro i k
    simp only [KWCPhys363.C, Matrix.smul_apply, smul_eq_mul]
    exact (hsc.inv₀ hs0).mul continuousOn_const
  have hVm : ∀ i k, ContinuousOn (fun h => KWCPhys363.V0 h i k) (Set.Ioo 0 1) := by
    intro i k
    simp only [KWCPhys363.V0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine ((hp.div hhq hhq0).mul continuousOn_const).add
      (((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).div
        hhq hhq0).mul continuousOn_const)
  have hconst : ∀ B : KWCPhys363.Mat24, ∀ i k,
      ContinuousOn (fun _ : ℝ => B i k) (Set.Ioo 0 1) := fun _ _ _ => continuousOn_const
  -- the angular term and the inner bracket
  have hAng : ContinuousOn (KWCPhys363.angular n g) (Set.Ioo 0 1) := by
    unfold KWCPhys363.angular
    apply continuousOn_pi.mpr
    intro k
    exact (continuousOn_const.mul ((continuous_apply k).comp_continuousOn hE)).add
      ((continuous_apply k).comp_continuousOn
        (hMV (fun _ => KWCPhys363.G) _ (hconst _) hE))
  have hLa : ContinuousOn
      (fun h => ((KWCPhys363.a h : ℂ)) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend g h))
      (Set.Ioo 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn ha).smul
      (hMV (fun _ => KWCPhys363.L) _ (hconst _) hE)
  have hT : ContinuousOn (KWCPhys363.Tn n g) (Set.Ioo 0 1) := by
    unfold KWCPhys363.Tn
    refine hMV (fun h => (KWCPhys363.M h).transpose) _ hM ?_
    exact ((hMV _ _ hAm hD).add (hMV _ _ hCm (hAng.add hLa))).add (hMV _ _ hVm hE)
  have hF : ContinuousOn
      (fun h => KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h)
      (Set.Ioo 0 1) := hT.sub (continuousOn_const.smul hE)
  unfold KWCPhys363.square
  apply continuousOn_finset_sum
  intro k _
  exact (((continuous_apply k).comp_continuousOn hF).norm).pow 2
end CPhysDomainBnDensityContinuity119
