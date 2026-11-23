import EndScalarTransfer
import PhysicalComparison

/-! Exact charge-two model from its explicit polynomial amplitude and actual log jets.
No existence or regularity of the unknown scalar U is asserted. -/
noncomputable section
open scoped Topology
namespace KWChargeTwoModel
open KWCoordinateLaplacian KWEndScalarTransfer KWEndCollarGeometry

def amplitude (x w y : ℝ) : ℝ := y * (x^2+w^2+4*y^2/3)

theorem modelScalar_eq (p : Point) : modelScalar p = Real.log (amplitude p.1 p.2.1 p.2.2) := by
  unfold modelScalar amplitude
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [planar,pow_two]

private theorem amplitude_positive (x w y : ℝ) (hy : 0 < y) : 0 < amplitude x w y := by
  unfold amplitude
  positivity

private theorem first_x (x w y : ℝ) : HasDerivAt (fun t => amplitude t w y) (2*x*y) x := by
  convert (((((hasDerivAt_id x).pow 2).add_const (w^2)).add_const (4*y^2/3)).const_mul y) using 1
  dsimp
  ring

private theorem first_w (x w y : ℝ) : HasDerivAt (fun t => amplitude x t y) (2*w*y) w := by
  convert (((((hasDerivAt_id w).pow 2).const_add (x^2)).add_const (4*y^2/3)).const_mul y) using 1
  dsimp
  ring

private theorem first_y (x w y : ℝ) :
    HasDerivAt (fun t => amplitude x w t) (x^2+w^2+4*y^2) y := by
  convert (hasDerivAt_id y).mul
    (((((hasDerivAt_id y).pow 2).const_mul 4).div_const 3).const_add (x^2+w^2)) using 1
  dsimp
  ring

private theorem second_x (x y : ℝ) : HasDerivAt (fun t : ℝ => 2*t*y) (2*y) x := by
  simpa using ((hasDerivAt_id x).const_mul 2).mul_const y

private theorem second_y (x w y : ℝ) : HasDerivAt (fun t : ℝ => x^2+w^2+4*t^2) (8*y) y := by
  convert (((hasDerivAt_id y).pow 2).const_mul 4).const_add (x^2+w^2) using 1
  dsimp
  ring

private theorem local_x (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ t in 𝓝 x, HasDerivAt (fun t => amplitude t w y) (2*t*y) t ∧ amplitude t w y ≠ 0 :=
  Filter.Eventually.of_forall (fun t => ⟨first_x t w y,ne_of_gt (amplitude_positive t w y hy)⟩)

private theorem local_w (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ t in 𝓝 w, HasDerivAt (fun t => amplitude x t y) (2*t*y) t ∧ amplitude x t y ≠ 0 :=
  Filter.Eventually.of_forall (fun t => ⟨first_w x t y,ne_of_gt (amplitude_positive x t y hy)⟩)

private theorem local_y (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ t in 𝓝 y, HasDerivAt (fun t => amplitude x w t) (x^2+w^2+4*t^2) t ∧ amplitude x w t ≠ 0 :=
  (lt_mem_nhds hy).mono (fun t ht => ⟨first_y x w t,ne_of_gt (amplitude_positive x w t ht)⟩)

theorem model_sliceRegular (p : Point) (hy : 0 < p.2.2) : SliceRegular modelScalar p := by
  have he : modelScalar = fun q : Point => Real.log (amplitude q.1 q.2.1 q.2.2) := funext modelScalar_eq
  rw [he]
  exact ⟨KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ (local_x _ _ _ hy) (second_x _ _),
    KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ (local_w _ _ _ hy) (second_x _ _),
    KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ (local_y _ _ _ hy) (second_y _ _ _)⟩

theorem model_exp_identity (p : Point) (hy : 0 < p.2.2) :
    Real.exp (-2*modelScalar p) = 1/(amplitude p.1 p.2.1 p.2.2)^2 := by
  rw [modelScalar_eq]
  exact KWLogResidual.exp_neg_two_log _ (amplitude_positive _ _ _ hy)

theorem model_equation (p : Point) (hy : 0 < p.2.2) :
    laplacian modelScalar p + ‖planar p‖^4 * Real.exp (-2*modelScalar p) = 0 := by
  obtain ⟨x,w,y⟩ := p
  have hp := amplitude_positive x w y hy
  have hs := KWLogResidual.log_laplacian_residual
    (fun t => amplitude t w y) (fun t => amplitude x t y) (fun t => amplitude x w t)
    (fun t => 2*t*y) (fun t => 2*t*y) (fun t => x^2+w^2+4*t^2)
    x w y (2*y) (2*y) (8*y) (amplitude x w y) ((x^2+w^2)^2)
    (local_x x w y hy) (local_w x w y hy) (local_y x w y hy)
    (second_x x y) (second_x w y) (second_y x w y) rfl rfl rfl
  have hnum : amplitude x w y * (2*y+2*y+8*y) -
      ((2*x*y)^2+(2*w*y)^2+(x^2+w^2+4*y^2)^2)+(x^2+w^2)^2 = 0 := by
    unfold amplitude
    ring
  rw [hnum] at hs
  have hzero := (mul_eq_zero.mp hs).resolve_left (ne_of_gt (sq_pos_of_pos hp))
  have he : modelScalar = fun q : Point => Real.log (amplitude q.1 q.2.1 q.2.2) := funext modelScalar_eq
  have hpot : ‖planar (x,w,y)‖^4 = (x^2+w^2)^2 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Complex.sq_norm,Complex.normSq_apply]
    simp only [planar,pow_two]
  rw [hpot,model_exp_identity _ hy,he]
  simpa only [laplacian,xSlice,wSlice,ySlice,mul_one_div] using hzero

end KWChargeTwoModel
