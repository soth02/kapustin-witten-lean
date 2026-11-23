import MinimumTarget
import AdmissibleDataFixture

/-! Job 212: Lean witness at review-203 scope. d* is the admissible fixture with
scalar log(y R0 R1). Proves ValidData, ScalarSmooth, S2 (M = 0), the exact
residual 1/65 at (4,0,1), hence not S1, and the reduction to GAP-EXIST. -/
noncomputable section
namespace KWDataExist212
open KWTargetApproximation KWMinimumTarget
open scoped ContDiff Topology

/-- The fixture with its scalar replaced (all other fields literal fixture fields). -/
noncomputable def withScalar (u : KWCoordinateLaplacian.Point → ℝ) : KWTargetApproximation.Data :=
  { KWTargetAdmissibleDataFixture.data with scalar := u }

noncomputable def scal (z : KWCoordinateLaplacian.Point) : ℝ :=
  Real.log (z.2.2 * (Real.sqrt ((z.1-4)^2+z.2.1^2+z.2.2^2) *
    Real.sqrt ((z.1-(-4))^2+z.2.1^2+z.2.2^2)))

noncomputable def dstar : KWTargetApproximation.Data := withScalar scal

theorem dstar_eq_card : dstar = { KWTargetAdmissibleDataFixture.data with
    scalar := fun z => Real.log (z.2.2 * (Real.sqrt ((z.1-4)^2+z.2.1^2+z.2.2^2) *
      Real.sqrt ((z.1-(-4))^2+z.2.1^2+z.2.2^2))) } := rfl

theorem withScalar_valid (u : KWCoordinateLaplacian.Point → ℝ) :
    KWTargetApproximation.ValidData (withScalar u) :=
  KWTargetAdmissibleDataFixture.valid_data

theorem dstar_valid : KWTargetApproximation.ValidData dstar := withScalar_valid scal

theorem dstar_smooth : KWMinimumTarget.ScalarSmooth dstar := by
  have hq : ∀ c : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : KWCoordinateLaplacian.Point => (z.1-c)^2+z.2.1^2+z.2.2^2) := fun c =>
    (((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
      ((contDiff_snd.comp contDiff_snd).pow 2)
  have hpos : ∀ c : ℝ, ∀ z ∈ KWMinimumTarget.scalarHalfSpace,
      0 < (z.1-c)^2+z.2.1^2+z.2.2^2 := fun c z hz => by
    have h : (0:ℝ) < z.2.2 := hz
    nlinarith [sq_nonneg (z.1-c), sq_nonneg z.2.1, mul_pos h h]
  have hy : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : KWCoordinateLaplacian.Point => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hs := fun c => (hq c).contDiffOn.sqrt (fun z hz => (hpos c z hz).ne')
  have harg := hy.contDiffOn.mul ((hs 4).mul (hs (-4)))
  show ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z : KWCoordinateLaplacian.Point =>
    Real.log (z.2.2 * (Real.sqrt ((z.1-4)^2+z.2.1^2+z.2.2^2) *
      Real.sqrt ((z.1-(-4))^2+z.2.1^2+z.2.2^2)))) KWMinimumTarget.scalarHalfSpace
  exact harg.log (fun z hz => by
    have h1 : (0:ℝ) < z.2.2 := hz
    exact (mul_pos h1 (mul_pos (Real.sqrt_pos.2 (hpos 4 z hz))
      (Real.sqrt_pos.2 (hpos (-4) z hz)))).ne')

theorem dstar_center0 : KWTargetApproximation.center dstar 0 = 4 := by
  simp [KWTargetApproximation.center, dstar, withScalar, KWTargetAdmissibleDataFixture.data]

theorem dstar_center1 : KWTargetApproximation.center dstar 1 = -4 := by
  simp [KWTargetApproximation.center, dstar, withScalar, KWTargetAdmissibleDataFixture.data]

theorem dstar_U (p : KWTargetPerturbation.Point) :
    KWTargetApproximation.U dstar p = Real.log (p 3 * KWTargetApproximation.distanceProduct dstar p) := by
  show Real.log (p 3 * (Real.sqrt ((p 1-4)^2+(p 2)^2+(p 3)^2) *
    Real.sqrt ((p 1-(-4))^2+(p 2)^2+(p 3)^2))) = _
  simp only [KWTargetApproximation.distanceProduct, KWTargetApproximation.distance,
    dstar_center0, dstar_center1]

/-- S2 with the witness M = 0. -/
theorem dstar_S2 : KWMinimumTarget.S2 dstar :=
  ⟨0, le_refl 0, fun p _ => by rw [dstar_U, sub_self, abs_zero]⟩

/-! Slice derivatives. -/

theorem hasDerivAt_sq (c k t : ℝ) : HasDerivAt (fun t => (t-c)^2+k) (2*(t-c)) t := by
  have := (((hasDerivAt_id t).sub_const c).pow 2).add_const k
  convert this using 1
  simp

theorem hasDerivAt_halfLog (c k : ℝ) (hk : 0 < k) (t : ℝ) :
    HasDerivAt (fun t => Real.log ((t-c)^2+k)/2) ((t-c)/((t-c)^2+k)) t := by
  have hpos : (t-c)^2+k ≠ 0 := (by nlinarith [sq_nonneg (t-c)] : 0 < (t-c)^2+k).ne'
  have h2 := ((hasDerivAt_sq c k t).log hpos).div_const 2
  convert h2 using 1
  field_simp
  ring

theorem hasDerivAt_ratio (c k : ℝ) (hk : 0 < k) (t : ℝ) :
    HasDerivAt (fun t => (t-c)/((t-c)^2+k)) ((k-(t-c)^2)/((t-c)^2+k)^2) t := by
  have hpos : (t-c)^2+k ≠ 0 := (by nlinarith [sq_nonneg (t-c)] : 0 < (t-c)^2+k).ne'
  have h0 : HasDerivAt (fun t => t-c) 1 t := (hasDerivAt_id t).sub_const c
  have := h0.div (hasDerivAt_sq c k t) hpos
  convert this using 1
  field_simp
  ring

theorem deriv2_one (c k : ℝ) (hk : 0 < k) (t0 : ℝ) :
    deriv (deriv (fun t => Real.log ((t-c)^2+k)/2)) t0 = (k-(t0-c)^2)/((t0-c)^2+k)^2 := by
  have hd : deriv (fun t => Real.log ((t-c)^2+k)/2) = fun t => (t-c)/((t-c)^2+k) := by
    funext t
    exact (hasDerivAt_halfLog c k hk t).deriv
  rw [hd]
  exact (hasDerivAt_ratio c k hk t0).deriv

theorem deriv2_sum (c1 k1 c2 k2 : ℝ) (h1 : 0 < k1) (h2 : 0 < k2) (t0 : ℝ) :
    deriv (deriv (fun t => Real.log ((t-c1)^2+k1)/2 + Real.log ((t-c2)^2+k2)/2)) t0 =
      (k1-(t0-c1)^2)/((t0-c1)^2+k1)^2 + (k2-(t0-c2)^2)/((t0-c2)^2+k2)^2 := by
  have hd : deriv (fun t => Real.log ((t-c1)^2+k1)/2 + Real.log ((t-c2)^2+k2)/2) =
      fun t => (t-c1)/((t-c1)^2+k1) + (t-c2)/((t-c2)^2+k2) := by
    funext t
    exact ((hasDerivAt_halfLog c1 k1 h1 t).add (hasDerivAt_halfLog c2 k2 h2 t)).deriv
  rw [hd]
  exact ((hasDerivAt_ratio c1 k1 h1 t0).add (hasDerivAt_ratio c2 k2 h2 t0)).deriv

/-- Second derivative at 1 of a function equal near 1 (on t > 0) to 2 log t + g(t). -/
theorem deriv2_twoLog (f : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hf : ∀ t, 0 < t → f t = 2*Real.log t + Real.log ((t-0)^2+k)/2) :
    deriv (deriv f) 1 = -2 + (k-(1-0)^2)/((1-0)^2+k)^2 := by
  have hev : f =ᶠ[𝓝 (1:ℝ)] fun t => 2*Real.log t + Real.log ((t-0)^2+k)/2 := by
    filter_upwards [Ioi_mem_nhds (one_pos : (0:ℝ) < 1)] with t ht
    exact hf t ht
  have hd : deriv f =ᶠ[𝓝 (1:ℝ)] fun t => 2*t⁻¹ + (t-0)/((t-0)^2+k) := by
    filter_upwards [hev.deriv, Ioi_mem_nhds (one_pos : (0:ℝ) < 1)] with t h ht
    rw [h]
    have ht' : (t:ℝ) ≠ 0 := (show (0:ℝ) < t from ht).ne'
    exact (((Real.hasDerivAt_log ht').const_mul 2).add (hasDerivAt_halfLog 0 k hk t)).deriv
  rw [hd.deriv_eq]
  have := ((hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)).const_mul 2).add (hasDerivAt_ratio 0 k hk 1)
  rw [this.deriv]
  norm_num

theorem log_sqrt_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (Real.sqrt a * Real.sqrt b) = Real.log a/2 + Real.log b/2 := by
  rw [Real.log_mul (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hb).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hb.le]

theorem xslice_eq : KWCoordinateLaplacian.xSlice scal ((4:ℝ),(0:ℝ),(1:ℝ)) =
    fun t => Real.log ((t-4)^2+1)/2 + Real.log ((t-(-4))^2+1)/2 := by
  funext t
  show Real.log ((1:ℝ) * (Real.sqrt ((t-4)^2+(0:ℝ)^2+(1:ℝ)^2) *
    Real.sqrt ((t-(-4))^2+(0:ℝ)^2+(1:ℝ)^2))) = _
  have e1 : (t-4)^2+(0:ℝ)^2+(1:ℝ)^2 = (t-4)^2+1 := by ring
  have e2 : (t-(-4))^2+(0:ℝ)^2+(1:ℝ)^2 = (t-(-4))^2+1 := by ring
  rw [one_mul, e1, e2]
  exact log_sqrt_mul _ _ (by positivity) (by positivity)

theorem wslice_eq : KWCoordinateLaplacian.wSlice scal ((4:ℝ),(0:ℝ),(1:ℝ)) =
    fun t => Real.log ((t-0)^2+1)/2 + Real.log ((t-0)^2+65)/2 := by
  funext t
  show Real.log ((1:ℝ) * (Real.sqrt (((4:ℝ)-4)^2+t^2+(1:ℝ)^2) *
    Real.sqrt (((4:ℝ)-(-4))^2+t^2+(1:ℝ)^2))) = _
  have e1 : ((4:ℝ)-4)^2+t^2+(1:ℝ)^2 = (t-0)^2+1 := by ring
  have e2 : ((4:ℝ)-(-4))^2+t^2+(1:ℝ)^2 = (t-0)^2+65 := by ring
  rw [one_mul, e1, e2]
  exact log_sqrt_mul _ _ (by positivity) (by positivity)

theorem yslice_eq (t : ℝ) (ht : 0 < t) : KWCoordinateLaplacian.ySlice scal ((4:ℝ),(0:ℝ),(1:ℝ)) t =
    2*Real.log t + Real.log ((t-0)^2+64)/2 := by
  show Real.log (t * (Real.sqrt (((4:ℝ)-4)^2+(0:ℝ)^2+t^2) *
    Real.sqrt (((4:ℝ)-(-4))^2+(0:ℝ)^2+t^2))) = _
  have e1 : ((4:ℝ)-4)^2+(0:ℝ)^2+t^2 = t^2 := by ring
  have e2 : ((4:ℝ)-(-4))^2+(0:ℝ)^2+t^2 = (t-0)^2+64 := by ring
  have hq : (0:ℝ) < (t-0)^2+64 := by positivity
  rw [e1, e2, Real.sqrt_sq ht.le, Real.log_mul ht.ne' (mul_pos ht (Real.sqrt_pos.2 hq)).ne',
    Real.log_mul ht.ne' (Real.sqrt_pos.2 hq).ne', Real.log_sqrt hq.le]
  ring

theorem dstar_potential_p0 :
    KWPolynomialKWReconstruction.potential (KWTargetApproximation.roots dstar) ((4:ℝ),(0:ℝ),(1:ℝ)) = 0 := by
  simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential,
    KWTargetApproximation.roots, dstar, withScalar, KWTargetAdmissibleDataFixture.data, Fin.prod_univ_two]

/-- The exact residual of d* at (4,0,1): 1/65 = y²/(R0² R1²). -/
theorem residual_value : KWCoordinateLaplacian.scalarResidual
    (KWPolynomialKWReconstruction.potential (KWTargetApproximation.roots dstar)) dstar.scalar
    ((4:ℝ),(0:ℝ),(1:ℝ)) = 1/65 := by
  unfold KWCoordinateLaplacian.scalarResidual KWCoordinateLaplacian.laplacian
  rw [dstar_potential_p0, zero_mul, add_zero]
  change deriv (deriv (KWCoordinateLaplacian.xSlice scal ((4:ℝ),(0:ℝ),(1:ℝ)))) 4 +
    deriv (deriv (KWCoordinateLaplacian.wSlice scal ((4:ℝ),(0:ℝ),(1:ℝ)))) 0 +
    deriv (deriv (KWCoordinateLaplacian.ySlice scal ((4:ℝ),(0:ℝ),(1:ℝ)))) 1 = 1/65
  rw [xslice_eq, wslice_eq, deriv2_sum 4 1 (-4) 1 one_pos one_pos,
    deriv2_sum 0 1 0 65 one_pos (by norm_num), deriv2_twoLog _ 64 (by norm_num) yslice_eq]
  norm_num

theorem not_S1 : ¬ KWMinimumTarget.S1 dstar := by
  intro h
  have h0 := h ((4:ℝ),(0:ℝ),(1:ℝ)) (show (0:ℝ) < 1 from one_pos)
  rw [residual_value] at h0
  norm_num at h0

/-- Reduction: a scalar u solving S1-S3 with ScalarSmooth at a = 4 (the fixture
geometry) gives the Input-1 data; the remaining obligation is GAP-EXIST. -/
theorem reduction :
    (∃ u : KWCoordinateLaplacian.Point → ℝ,
      KWMinimumTarget.ScalarSmooth (withScalar u) ∧ KWMinimumTarget.S1 (withScalar u) ∧
      KWMinimumTarget.S2 (withScalar u) ∧ KWMinimumTarget.S3 (withScalar u)) →
    ∃ d : KWTargetApproximation.Data,
      KWTargetApproximation.ValidData d ∧ KWMinimumTarget.ScalarData d := by
  rintro ⟨u, h⟩
  exact ⟨withScalar u, withScalar_valid u, h⟩

theorem withScalar_a (u : KWCoordinateLaplacian.Point → ℝ) : (withScalar u).a = 4 := rfl

end KWDataExist212
