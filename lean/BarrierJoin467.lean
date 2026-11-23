import Imports467
set_option autoImplicit false
noncomputable section
namespace KWEJoin467
open KWCoordinateLaplacian KWDataExist212 KWMinimumTarget KWTargetApproximation KWBarrier437 KWRLap453
open scoped ContDiff

theorem coefficient_eq (p : Point) : coefficient p =
    ((p.1-4)^2+p.2.1^2)*((p.1+4)^2+p.2.1^2) :=
  KWScalarData417.potential_withScalar scal p

theorem coefficient_independent (u : Point → ℝ) (p : Point) :
    KWPolynomialKWReconstruction.potential (roots (withScalar u)) p = coefficient p := by
  rw [coefficient_eq, KWScalarData417.potential_withScalar]

theorem coefficient_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace := by
  have hx : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.1) := contDiff_fst
  have hw : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.2.1) := contDiff_fst.comp contDiff_snd
  have h := (((hx.sub (contDiff_const (c := (4 : Real)))).pow 2).add (hw.pow 2)).mul
    (((hx.add (contDiff_const (c := (4 : Real)))).pow 2).add (hw.pow 2))
  have he : coefficient = (fun p : Point => ((p.1-4)^2+p.2.1^2)*((p.1+4)^2+p.2.1^2)) := funext coefficient_eq
  rw [he]
  exact h.contDiffOn

theorem upper_contDiffOn : ContDiffOn ℝ (∞ : WithTop ℕ∞) upper scalarHalfSpace := by
  have hq : ∀ c : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Point => (z.1-c)^2+z.2.1^2+z.2.2^2) := fun c =>
    (((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
      ((contDiff_snd.comp contDiff_snd).pow 2)
  have hpos : ∀ c : ℝ, ∀ z ∈ scalarHalfSpace,
      0 < (z.1-c)^2+z.2.1^2+z.2.2^2 := fun c z hz => by
    have hy : 0 < z.2.2 := hz
    nlinarith [sq_nonneg (z.1-c), sq_nonneg z.2.1, sq_pos_of_pos hy]
  have hy : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Point => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hs := fun c => (hq c).contDiffOn.sqrt (fun z hz => (hpos c z hz).ne')
  have hg := ((hs 4).mul (hs (-4))).add ((hy.contDiffOn.pow 2).div_const 3)
  exact (hy.contDiffOn.mul hg).log (fun z hz =>
    (mul_pos hz (add_pos_of_pos_of_nonneg (prodR_pos z hz) (by positivity))).ne')

theorem floor_contDiffOn : ContDiffOn ℝ (∞ : WithTop ℕ∞) scal scalarHalfSpace :=
  KWDataExist212.dstar_smooth

theorem floor_eq_ua_zero : scal = ua 0 := by
  funext p
  simp only [scal, ua, ga, prodR, zero_mul, add_zero]

theorem residual_eq_slice (u : Point → ℝ) (hu : ContDiffOn ℝ 2 u scalarHalfSpace)
    (p : Point) (hp : p ∈ scalarHalfSpace) :
    residual u p = scalarResidual (KWPolynomialKWReconstruction.potential
      (roots (withScalar u))) u p := by
  unfold residual scalarResidual
  rw [(rlap isOpen_scalarHalfSpace hu hp).1, coefficient_independent]

theorem floor_strict_sub (p : Point) (hp : p ∈ scalarHalfSpace) : 0 < residual scal p := by
  rw [residual_eq_slice scal (floor_contDiffOn.of_le two_le_infty) p hp]
  rw [floor_eq_ua_zero, residual_ua 0 p (by norm_num) hp]
  have hy : 0 < p.2.2 := hp
  have hg := ga_pos 0 p (by norm_num) hy
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_mul, zero_div, mul_one] using
    (div_pos (sq_pos_of_pos hy) (sq_pos_of_pos hg))

theorem ceiling_strict_super (p : Point) (hp : p ∈ scalarHalfSpace) : residual upper p < 0 := by
  rw [residual_eq_slice upper (upper_contDiffOn.of_le two_le_infty) p hp]
  exact upper_strict_super p hp

theorem pinned_barrier_hyp : BarrierHyp scal upper :=
  ⟨floor_contDiffOn.of_le two_le_infty, upper_contDiffOn.of_le two_le_infty,
    fun p hp => (upper_bounds p hp).1,
    fun p hp => (floor_strict_sub p hp).le,
    fun p hp => (ceiling_strict_super p hp).le⟩

end KWEJoin467
