import Transport449
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWSeam449
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401

noncomputable def weight (mu : ℝ) (p : Point) : ℝ := rS (p 3) ^ mu

theorem weight_smooth (mu : ℝ) : ContDiffOn ℝ 1 (weight mu) Slab := by
  intro p hp
  have hr : ContDiffAt ℝ 1 (fun q : Point => rS (q 3)) p :=
    (rS_contDiff (n := 1)).contDiffAt.comp p (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff.contDiffAt
  exact ((Real.contDiffAt_rpow_const_of_ne (rS_pos hp.1 hp.2).ne').comp p hr).contDiffWithinAt

theorem shift_add (k : ℕ) (z : Fin 3 → ℤ) (p : Point) :
    shift k z p = p + shift k z 0 := by
  funext i
  dsimp [shift]
  split_ifs <;> simp

theorem fderiv_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (z : Fin 3 → ℤ) (f : Point → F)
    (hf : ∀ p, f (shift k z p) = f p) (p : Point) :
    fderiv ℝ f (shift k z p) = fderiv ℝ f p := by
  rw [shift_add, ← fderiv_comp_add_right]
  congr 1
  funext q
  rw [← shift_add]
  exact hf q

theorem lift_weight_PhiF (k : ℕ) (mu : ℝ) (v : HmuSub k mu)
    {p : Point} (hp : p ∈ Q0box k) :
    lift k (v : MState k) p = weight mu p • PhiF k mu (mkH k mu v) p := by
  rw [KWC388.lift_eq_T268 k v hp]
  dsimp [weight, PhiF, Tq_mk]
  rw [smul_smul, ← Real.rpow_add (rS_pos hp.2.1 hp.2.2), add_neg_cancel,
    Real.rpow_zero, one_smul]

theorem fderiv_lift_bound (k : ℕ) (mu delta C : ℝ) (hd : 0 < delta)
    (v : HmuSub k mu) {p : Point} (hp : p ∈ Sd k delta)
    (hw : ‖weight mu p‖ ≤ C) (hdw : ‖fderiv ℝ (weight mu) p‖ ≤ C) :
    ‖fderiv ℝ (lift k (v : MState k)) p‖ ≤ (C * (4 / delta) + C) * ‖mkH k mu v‖ := by
  have hev : lift k (v : MState k) =ᶠ[𝓝 p] (fun q => weight mu q • PhiF k mu (mkH k mu v) q) :=
    Filter.eventuallyEq_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp.1)
      (fun q hq => lift_weight_PhiF k mu v hq)
  have hs : IsOpen Slab := isOpen_lt continuous_const (continuous_apply 3) |>.inter
    (isOpen_lt (continuous_apply 3) continuous_const)
  have hwp : DifferentiableAt ℝ (weight mu) p :=
    ((weight_smooth mu).differentiableOn le_rfl p hp.1.2).differentiableAt (hs.mem_nhds hp.1.2)
  rw [hev.fderiv_eq, fderiv_smul hwp (PhiF_diff _ hp.1)]
  calc
    _ ≤ ‖weight mu p • fderiv ℝ (PhiF k mu (mkH k mu v)) p‖ +
      ‖(fderiv ℝ (weight mu) p).smulRight (PhiF k mu (mkH k mu v) p)‖ := norm_add_le _ _
    _ ≤ ‖weight mu p‖ * ‖fderiv ℝ (PhiF k mu (mkH k mu v)) p‖ +
      ‖fderiv ℝ (weight mu) p‖ * ‖PhiF k mu (mkH k mu v) p‖ := by
        exact add_le_add (ContinuousLinearMap.opNorm_smul_le _ _)
          (ContinuousLinearMap.norm_smulRight_apply _ _).le
    _ ≤ C * ((4 / delta) * ‖mkH k mu v‖) + C * ‖mkH k mu v‖ := by
      apply add_le_add
      · exact mul_le_mul hw (fderiv_PhiF_le _ hp hd) (norm_nonneg _) (le_trans (norm_nonneg _) hw)
      · exact mul_le_mul hdw (PhiF_le _ hp.1) (norm_nonneg _) (le_trans (norm_nonneg _) hdw)
    _ = _ := by ring
end KWSeam449
