import Input3AllPeriodAction
import Input3AllPeriodBranchRatio
open Set MeasureTheory GmOffDiagSym159 Input3SeparatedKernel GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem reciprocal_square {y : ℝ} (hy : 0<y) (hy4 : y≤4) :
    (∫ s : ℝ in y..4, s ^ (-2:ℤ)) = y⁻¹-(4:ℝ)⁻¹ := by
  rw [integral_zpow (Or.inr ⟨by decide,?_⟩)]
  · norm_num
    ring
  · rw [uIcc_of_le hy4];exact fun h => (not_le_of_gt hy) h.1

theorem solution_bounds (k : ℕ) (n : Lattice) (hn : n≠0) (g : ℝ→Vec) (hc : ContinuousOn g (Ioo 0 4))
    {B : ℝ} (hB : 0≤B) (hb : ∀ s ∈ Ioo (0:ℝ) 4, ‖g s‖≤B) :
    ∃ A : ℝ, 0≤A ∧ ∀ y : ℝ, 0<y → y≤4 →
      IntervalIntegrable (integrand true k n y g) volume 0 y ∧
      IntervalIntegrable (integrand false k n y g) volume y 4 ∧ ‖action k n g y‖ ≤ A := by
  obtain ⟨C,hC,H⟩ := nonzero_ratios k n hn
  refine ⟨2*(C*B),by positivity,?_⟩
  intro y hy hy4
  have hlow (s : ℝ) (hs : s∈Ioo (0:ℝ) y) : ‖integrand true k n y g s‖≤C*B/y := by
    apply (integrand_bound true k n y g hs.1).trans
    have h := (H hs.1 hs.2.le hy4).1
    have h' := mul_le_mul h (hb s ⟨hs.1,lt_of_lt_of_le hs.2 hy4⟩) (norm_nonneg _) (mul_nonneg hC.le (div_pos hs.1 hy).le)
    apply (mul_le_mul_of_nonneg_left h' (inv_pos.mpr hs.1).le).trans_eq
    field_simp [hs.1.ne',hy.ne'];ring
  have hup (s : ℝ) (hs : s∈Ioo y 4) : ‖integrand false k n y g s‖≤(C*B*y)*(s^(-2:ℤ)) := by
    have hs0 := hy.trans hs.1
    apply (integrand_bound false k n y g hs0).trans
    have h := (H hy hs.1.le hs.2.le).2
    have h' := mul_le_mul h (hb s ⟨hs0,hs.2⟩) (norm_nonneg _) (mul_nonneg hC.le (div_pos hy hs0).le)
    apply (mul_le_mul_of_nonneg_left h' (inv_pos.mpr hs0).le).trans_eq
    change s⁻¹*(C*(y/s)*B)=(C*B*y)*(s^2)⁻¹
    field_simp [hs0.ne'];ring
  have hl := dominated_interval hy.le ((integrand_cont true k n y hc).mono (fun s hs => ⟨hs.1,lt_of_lt_of_le hs.2 hy4⟩))
    (intervalIntegrable_const (c:=C*B/y)) hlow
  have hci : ContinuousOn (fun s : ℝ => (C*B*y)*(s^(-2:ℤ))) (uIcc y 4) := by
    rw [uIcc_of_le hy4]
    apply continuousOn_const.mul
    intro s hs
    exact (continuousAt_id.zpow₀ _ (Or.inl (hy.trans_le hs.1).ne')).continuousWithinAt
  have hu := dominated_interval hy4 ((integrand_cont false k n y hc).mono (fun s hs => ⟨hy.trans hs.1,hs.2⟩))
    hci.intervalIntegrable hup
  refine ⟨hl.1,hu.1,(norm_add_le ..).trans ((add_le_add hl.2 hu.2).trans ?_)⟩
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,reciprocal_square hy hy4]
  have he : y*(C*B/y)=C*B := by field_simp
  rw [he]
  have hx : C*B*y*(y⁻¹-(4:ℝ)⁻¹) ≤ C*B*y*y⁻¹ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hx' : C*B*y*y⁻¹=C*B := by rw [mul_assoc, mul_inv_cancel₀ hy.ne',mul_one]
  rw [hx'] at hx
  linarith only [hx]

end Input3AllPeriod
