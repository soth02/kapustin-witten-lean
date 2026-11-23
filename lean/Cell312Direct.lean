import A3StaticSlices
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/IntervalRKA.lean; only import lines removed. -/
set_option autoImplicit false
set_option pp.fullNames true
open MeasureTheory Set
namespace HRKRKA300

-- The API discriminator is deliberately separate from the project-carrier join.
#check intervalIntegral.integral_deriv_eq_sub
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_mono_interval
#check Continuous.intervalIntegrable
#check ContDiff.continuous_deriv
#check ContDiff.differentiable
#check intervalIntegral.integral_nonneg
#check intervalIntegral.integral_add
#check intervalIntegral.integral_sub

theorem integral_square_sub (f : ℝ → ℝ) (hf : Continuous f) (a b k : ℝ) :
    (∫ x in a..b, (f x - k)^2) =
      (∫ x in a..b, (f x)^2) - 2*k*(∫ x in a..b, f x) + (b-a)*k^2 := by
  have hsq := (hf.pow 2).intervalIntegrable a b (μ := volume)
  have hlin : IntervalIntegrable (fun x => (2*k)*f x) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  calc
    (∫ x in a..b, (f x - k)^2) =
        ∫ x in a..b, ((f x)^2 - (2*k)*f x) + k^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hsq.sub hlin)
        (continuous_const.intervalIntegrable a b), intervalIntegral.integral_sub hsq hlin,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul]

theorem interval_cauchy_square (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, g x)^2 ≤ (b-a)*(∫ x in a..b, (g x)^2) := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  · let m := (∫ x in a..b, g x) / (b-a)
    have hm : (b-a)*m = ∫ x in a..b, g x := by
      dsimp [m]
      field_simp [ne_of_gt (sub_pos.mpr hlt)]
    have hz := intervalIntegral.integral_nonneg (μ := volume) hab
      (fun x (_ : x ∈ Icc a b) => sq_nonneg (g x - m))
    rw [integral_square_sub g hg a b m] at hz
    have hmul := mul_nonneg (sub_nonneg.mpr hab) hz
    rw [← hm] at hmul ⊢
    nlinarith only [hmul]

theorem interval_mean_minimizes (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (hab : a < b) (k : ℝ) :
    (∫ x in a..b, (f x - (∫ y in a..b, f y)/(b-a))^2) ≤
      ∫ x in a..b, (f x-k)^2 := by
  let m := (∫ y in a..b, f y)/(b-a)
  have hm : (b-a)*m = ∫ y in a..b, f y := by
    dsimp [m]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  change (∫ x in a..b, (f x-m)^2) ≤ _
  rw [integral_square_sub f hf a b m, integral_square_sub f hf a b k, ← hm]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (m-k))]

theorem interval_poincare (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (a ell : ℝ) (hell : 0 < ell) :
    (∫ x in a..a+ell, (f x - ell⁻¹*(∫ y in a..a+ell, f y))^2) ≤
      ell^2*(∫ x in a..a+ell, (deriv f x)^2) := by
  have hd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hab : a < a+ell := by linarith
  have henergy : 0 ≤ ∫ x in a..a+ell, (deriv f x)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
  have hp : ∀ x ∈ Icc a (a+ell), (f x-f a)^2 ≤
      ell*(∫ s in a..a+ell, (deriv f s)^2) := by
    intro x hx
    have hftc := intervalIntegral.integral_deriv_eq_sub (fun y _ => hdiff y)
      (hd.intervalIntegrable a x (μ := volume))
    have hcs := interval_cauchy_square (deriv f) hd a x hx.1
    rw [hftc] at hcs
    have hmono : (∫ s in a..x, (deriv f s)^2) ≤ ∫ s in a..a+ell, (deriv f s)^2 :=
      intervalIntegral.integral_mono_interval (le_refl a) hx.1 hx.2
        (Filter.Eventually.of_forall (fun s => sq_nonneg _))
        ((hd.pow 2).intervalIntegrable a (a+ell))
    have hlen : 0 ≤ x-a := sub_nonneg.mpr hx.1
    calc
      (f x-f a)^2 ≤ (x-a)*(∫ s in a..x, (deriv f s)^2) := hcs
      _ ≤ (x-a)*(∫ s in a..a+ell, (deriv f s)^2) := mul_le_mul_of_nonneg_left hmono hlen
      _ ≤ ell*(∫ s in a..a+ell, (deriv f s)^2) := by
        apply mul_le_mul_of_nonneg_right _ henergy
        linarith [hx.2]
  have hm := interval_mean_minimizes f hf.continuous a (a+ell) hab (f a)
  have hi := intervalIntegral.integral_mono_on hab.le
    (((hf.continuous.sub continuous_const).pow 2).intervalIntegrable a (a+ell) (μ := volume))
    (continuous_const.intervalIntegrable a (a+ell) (μ := volume)) hp
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have havg : (∫ y in a..a+ell, f y)/(a+ell-a) =
      ell⁻¹*(∫ y in a..a+ell, f y) := by simp [div_eq_mul_inv, mul_comm]
  rw [havg] at hm
  calc
    _ ≤ (∫ x in a..a+ell, (f x-f a)^2) := hm
    _ ≤ ell^2*(∫ x in a..a+ell, (deriv f x)^2) := by nlinarith [hi]

end HRKRKA300

/- Accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/ControlsRKA.lean.
   Imports removed; the two moment proofs use `convert hi` because the combined
   Mathlib import set otherwise simplifies their local equality to True. -/
set_option autoImplicit false
open MeasureTheory Set
namespace HRKRKA300

theorem interval_poincare_Icc (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (a ell : ℝ) (hell : 0 < ell) :
    (∫ x in Icc a (a+ell), (f x-ell⁻¹*(∫ y in Icc a (a+ell), f y))^2) ≤
      ell^2*(∫ x in Icc a (a+ell), (deriv f x)^2) := by
  have hab : a ≤ a+ell := by linarith
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] using
    interval_poincare f hf a ell hell

theorem constant_member (k : ℝ) : ContDiff ℝ 1 (fun _ : ℝ => k) := contDiff_const

theorem constant_deviation (k a ell : ℝ) (hell : 0 < ell) :
    (∫ x in a..a+ell, (k-ell⁻¹*(∫ _ in a..a+ell, k))^2) = 0 := by
  have he : ell ≠ 0 := ne_of_gt hell
  simp [intervalIntegral.integral_const, he]

theorem affine_member : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id

theorem affine_mean : (∫ x in (0 : ℝ)..1, x) = (1/2 : ℝ) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y^2/2) x x := by
    intro x _
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp only [id_eq] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.intervalIntegrable 0 1 (μ := volume))
  convert hi using 1 <;> norm_num

theorem affine_square_integral : (∫ x in (0 : ℝ)..1, x^2) = (1/3 : ℝ) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y^3/3) (x^2) x := by
    intro x _
    convert ((hasDerivAt_id x).pow 3).div_const 3 using 1 <;> simp only [id_eq] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.pow 2).intervalIntegrable 0 1 (μ := volume))
  convert hi using 1 <;> norm_num

theorem affine_deviation : (∫ x in (0 : ℝ)..1, (x-(1/2 : ℝ))^2) = (1/12 : ℝ) := by
  rw [integral_square_sub (fun x : ℝ => x) continuous_id 0 1 (1/2),
    affine_square_integral, affine_mean]
  norm_num

theorem affine_derivative_energy : (∫ x in (0 : ℝ)..1, (deriv (fun y : ℝ => y) x)^2) = 1 := by
  simp

theorem affine_positive_twin :
    (∫ x in (0 : ℝ)..1, (x-(1/2 : ℝ))^2) ≤
      (∫ x in (0 : ℝ)..1, (deriv (fun y : ℝ => y) x)^2) := by
  rw [affine_deviation, affine_derivative_energy]
  norm_num

-- Compiled negation of the RHS-zero mutant, not a failed proof script.
theorem mutant_rhs_zero_refuted :
    ¬ ((∫ x in (0 : ℝ)..1, (x-(1/2 : ℝ))^2) ≤
      0*(∫ x in (0 : ℝ)..1, (deriv (fun y : ℝ => y) x)^2)) := by
  rw [affine_deviation]
  norm_num

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/CoordinateRKA.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices
namespace HRKRKA300

theorem coordinate_slice_deriv (f : SpatialPoint → ℝ) (z : SpatialPoint)
    (axis : Fin 3) (t : ℝ) :
    spatialCoordDeriv f (Function.update z axis t) axis =
      deriv (fun s => f (Function.update z axis s)) t := by
  simp only [spatialCoordDeriv, Function.update_same, Function.update_idem]

theorem coordinate_interval_poincare (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (z c : SpatialPoint) (axis : Fin 3) (ell : ℝ) (hell : 0 < ell) :
    (∫ t in c axis..c axis+ell,
      (f (Function.update z axis t) -
        ell⁻¹*(∫ s in c axis..c axis+ell, f (Function.update z axis s)))^2) ≤
      ell^2*(∫ t in c axis..c axis+ell,
        (spatialCoordDeriv f (Function.update z axis t) axis)^2) := by
  have hc : ContDiff ℝ 1 (fun t => f (Function.update z axis t)) :=
    hf.comp (contDiff_update 1 z axis)
  simpa only [coordinate_slice_deriv] using
    interval_poincare (fun t => f (Function.update z axis t)) hc (c axis) ell hell

theorem spatial_deriv_constant (k : ℝ) (z : SpatialPoint) (axis : Fin 3) :
    spatialCoordDeriv (fun _ : SpatialPoint => k) z axis = 0 := by
  simp [spatialCoordDeriv]

theorem spatial_deriv_affine (z : SpatialPoint) (axis : Fin 3) :
    spatialCoordDeriv (fun q : SpatialPoint => q 0) z axis =
      if axis=0 then 1 else 0 := by
  classical
  by_cases h : axis=0
  · subst axis
    simp [spatialCoordDeriv]
  · have h0 : (0 : Fin 3) ≠ axis := Ne.symm h
    simp [spatialCoordDeriv, Function.update_apply, h, h0]

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/PairPathRKA.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices
namespace HRKRKA300

theorem interval_difference_square (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (a ell x y : ℝ) (hell : 0 < ell) (hx : x ∈ Icc a (a+ell)) (hy : y ∈ Icc a (a+ell)) :
    (f x-f y)^2 ≤ ell*(∫ t in a..a+ell, (deriv f t)^2) := by
  have hd := hf.continuous_deriv (by norm_num)
  have hdiff := hf.differentiable (by norm_num)
  have hE : 0 ≤ ∫ t in a..a+ell, (deriv f t)^2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)
  have hordered : ∀ u v : ℝ, u ∈ Icc a (a+ell) → v ∈ Icc a (a+ell) → u ≤ v →
      (f v-f u)^2 ≤ ell*(∫ t in a..a+ell, (deriv f t)^2) := by
    intro u v hu hv huv
    have hi := intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff t)
      (hd.intervalIntegrable u v (μ := volume))
    have hcs := interval_cauchy_square (deriv f) hd u v huv
    rw [hi] at hcs
    have hmono : (∫ t in u..v, (deriv f t)^2) ≤ ∫ t in a..a+ell, (deriv f t)^2 :=
      intervalIntegral.integral_mono_interval hu.1 huv hv.2
        (Filter.Eventually.of_forall (fun t => sq_nonneg _))
        ((hd.pow 2).intervalIntegrable a (a+ell))
    calc
      (f v-f u)^2 ≤ (v-u)*(∫ t in u..v, (deriv f t)^2) := hcs
      _ ≤ (v-u)*(∫ t in a..a+ell, (deriv f t)^2) :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr huv)
      _ ≤ ell*(∫ t in a..a+ell, (deriv f t)^2) := by
        apply mul_le_mul_of_nonneg_right _ hE
        linarith [hu.1, hv.2]
  rcases le_total x y with hxy | hyx
  · have h := hordered x y hx hy hxy
    nlinarith
  · exact hordered y x hy hx hyx

theorem three_step_square (p q r s : ℝ) :
    (p-s)^2 ≤ 3*((p-q)^2+(q-r)^2+(r-s)^2) := by
  nlinarith [sq_nonneg ((p-q)-(q-r)), sq_nonneg ((q-r)-(r-s)),
    sq_nonneg ((p-q)-(r-s))]

theorem coordinate_pair_square (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (z c : SpatialPoint) (axis : Fin 3) (ell x y : ℝ) (hell : 0 < ell)
    (hx : x ∈ Icc (c axis) (c axis+ell)) (hy : y ∈ Icc (c axis) (c axis+ell)) :
    (f (Function.update z axis x)-f (Function.update z axis y))^2 ≤
      ell*(∫ t in c axis..c axis+ell,
        (spatialCoordDeriv f (Function.update z axis t) axis)^2) := by
  have hc : ContDiff ℝ 1 (fun t => f (Function.update z axis t)) :=
    hf.comp (contDiff_update 1 z axis)
  simpa only [coordinate_slice_deriv] using
    interval_difference_square (fun t => f (Function.update z axis t)) hc
      (c axis) ell x y hell hx hy

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/CubeBridgeRKA.lean; only import lines removed. -/
set_option autoImplicit false
set_option pp.fullNames true
open MeasureTheory Set
namespace HRKRKA300

noncomputable def cube {n : ℕ} (c : Fin n → ℝ) (ell : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Set.Icc (c i) (c i+ell))

-- This is the first product-integral bridge needed by the literal cube proof.
theorem cube_fubini_step {n : ℕ} (c : Fin (n+1) → ℝ) (ell : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : IntegrableOn f (cube c ell)) :
    (∫ z in cube c ell, f z) =
      ∫ x in Icc (c 0) (c 0+ell),
        ∫ v in cube (fun j : Fin n => c j.succ) ell, f (Fin.cons x v) := by
  let μ : Fin (n+1) → Measure ℝ := fun i => volume.restrict (Icc (c i) (c i+ell))
  have he := (measurePreserving_piFinSuccAbove μ 0).symm
  have hm : volume.restrict (cube c ell) = Measure.pi μ := by
    rw [volume_pi, cube, Measure.restrict_pi_pi]
  change Integrable f (volume.restrict (cube c ell)) at hf
  change (∫ z, f z ∂volume.restrict (cube c ell)) = _
  rw [hm] at hf ⊢
  rw [← he.integral_comp']
  simp only [Fin.zero_succAbove]
  have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p))
      ((μ 0).prod (Measure.pi (fun j => μ (Fin.succ j)))) := by
    simpa only [Fin.zero_succAbove] using
      (he.integrable_comp_emb (g := f) (MeasurableEquiv.measurableEmbedding _)).mpr hf
  rw [integral_prod _ hprod]
  have htail : Measure.pi (fun j : Fin n => μ j.succ) =
      volume.restrict (cube (fun j : Fin n => c j.succ) ell) := by
    rw [volume_pi, cube, Measure.restrict_pi_pi]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove]
  rw [htail]
  rfl

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/CubeControlsRKA.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices
namespace HRKRKA300

theorem cube_mem_iff {n : ℕ} (c z : Fin n → ℝ) (ell : ℝ) :
    z ∈ cube c ell ↔ ∀ i, c i ≤ z i ∧ z i ≤ c i+ell := by
  simp only [cube, mem_pi, mem_univ, true_implies, mem_Icc]

theorem cube_volume {n : ℕ} (c : Fin n → ℝ) (ell : ℝ) :
    volume (cube c ell) = ENNReal.ofReal ell ^ n := by
  rw [cube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

theorem cube_compact {n : ℕ} (c : Fin n → ℝ) (ell : ℝ) : IsCompact (cube c ell) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem cube_integrable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (c : Fin n → ℝ) (ell : ℝ) : IntegrableOn f (cube c ell) :=
  hf.continuousOn.integrableOn_compact (cube_compact c ell)

theorem lower_face_member : (fun _ : Fin 3 => (0 : ℝ)) ∈ cube (fun _ => 0) 1 := by
  rw [cube_mem_iff]
  intro i
  norm_num

theorem upper_face_member : (fun _ : Fin 3 => (1 : ℝ)) ∈ cube (fun _ => 0) 1 := by
  rw [cube_mem_iff]
  intro i
  norm_num

theorem outside_nonmember : (fun _ : Fin 3 => (2 : ℝ)) ∉ cube (fun _ => 0) 1 := by
  intro h
  have hi := (cube_mem_iff _ _ _).mp h 0
  norm_num at hi

theorem unitcube_coordinate_integral (g : ℝ → ℝ) :
    (∫ z in cube (fun _ : Fin 3 => 0) 1, g (z 0)) = ∫ t in Icc (0 : ℝ) 1, g t := by
  classical
  let f : Fin 3 → ℝ → ℝ := fun i =>
    (Icc (0 : ℝ) 1).indicator (fun t => if i=0 then g t else 1)
  have he : (cube (fun _ : Fin 3 => 0) 1).indicator (fun z => g (z 0)) =
      (fun z => ∏ i : Fin 3, f i (z i)) := by
    funext z
    by_cases hz : z ∈ cube (fun _ : Fin 3 => 0) 1
    · have hh : ∀ i, z i ∈ Icc (0 : ℝ) 1 := by
        simpa only [cube, mem_pi, mem_univ, true_implies, zero_add] using hz
      simp only [indicator_of_mem hz]
      simp [f, indicator_of_mem (hh _), Fin.prod_univ_succ]
    · have hh : ¬ ∀ i, z i ∈ Icc (0 : ℝ) 1 := by
        simpa only [cube, mem_pi, mem_univ, true_implies, zero_add] using hz
      obtain ⟨i, hi⟩ := not_forall.mp hh
      rw [indicator_of_not_mem hz]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, indicator_of_not_mem hi]
  rw [← integral_indicator (cube_compact (fun _ : Fin 3 => 0) 1).measurableSet,
    he, integral_fintype_prod_eq_prod]
  simp [f, Fin.prod_univ_succ, integral_indicator measurableSet_Icc,
    integral_const, Real.volume_Icc]

theorem unitcube_affine_deviation :
    (∫ z in cube (fun _ : Fin 3 => 0) 1, (z 0-(1/2 : ℝ))^2) = (1/12 : ℝ) := by
  rw [unitcube_coordinate_integral (fun t : ℝ => (t-(1/2 : ℝ))^2)]
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    using affine_deviation

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/FiberControlsRKA.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices
namespace HRKRKA300

abbrev Fiber := EuclideanSpace ℝ KWRegularityImports.Slot
noncomputable def fixtureVector : Fiber := EuclideanSpace.single (0,0,0) 1
noncomputable def affineField (z : SpatialPoint) : Fiber := (z 0) • fixtureVector

theorem fixtureVector_norm : ‖fixtureVector‖ = 1 := by simp [fixtureVector]

theorem affineField_member : ContDiff ℝ 1 affineField := by
  exact (contDiff_apply ℝ ℝ (0 : Fin 3)).smul contDiff_const

theorem affineField_mean :
    (∫ z in cube (fun _ : Fin 3 => 0) 1, affineField z) = (1/2 : ℝ) • fixtureVector := by
  simp only [affineField, integral_smul_const]
  rw [unitcube_coordinate_integral (fun t : ℝ => t)]
  congr 1
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    using affine_mean

theorem affineField_deviation :
    (∫ z in cube (fun _ : Fin 3 => 0) 1, ‖affineField z-(1/2 : ℝ) • fixtureVector‖^2) =
      (1/12 : ℝ) := by
  have hp : ∀ z : SpatialPoint,
      ‖affineField z-(1/2 : ℝ) • fixtureVector‖^2 = (z 0-(1/2 : ℝ))^2 := by
    intro z
    rw [affineField, ← sub_smul, norm_smul, fixtureVector_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
  simpa only [hp] using unitcube_affine_deviation

theorem affineField_spatial_deriv (z : SpatialPoint) (a : Fin 3) (i : KWRegularityImports.Slot) :
    spatialCoordDeriv (fun q => affineField q i) z a =
      if i=(0,0,0) then (if a=0 then 1 else 0) else 0 := by
  classical
  by_cases hi : i=(0,0,0)
  · simp only [affineField, fixtureVector, PiLp.smul_apply, EuclideanSpace.single_apply,
      hi, if_true, smul_eq_mul, mul_one]
    exact spatial_deriv_affine z a
  · simp [affineField, fixtureVector, PiLp.smul_apply, EuclideanSpace.single_apply, hi,
      spatialCoordDeriv, show i ≠ 0 from hi]

theorem affineField_energy_pointwise (z : SpatialPoint) :
    (∑ a : Fin 3, ∑ i : KWRegularityImports.Slot,
      (spatialCoordDeriv (fun q => affineField q i) z a)^2) = 1 := by
  classical
  simp [affineField_spatial_deriv]

theorem affineField_energy :
    (∫ z in cube (fun _ : Fin 3 => 0) 1,
      ∑ a : Fin 3, ∑ i : KWRegularityImports.Slot,
      (spatialCoordDeriv (fun q => affineField q i) z a)^2) = 1 := by
  simp only [affineField_energy_pointwise, integral_const]
  simp [measureReal_def, cube_volume]

theorem cube_affine_positive_twin : (1/12 : ℝ) ≤ 3*(1 : ℝ)^2*1 := by norm_num

theorem cube_mutant_rhs_zero_refuted :
    ¬ ((∫ z in cube (fun _ : Fin 3 => 0) 1, ‖affineField z-(1/2 : ℝ) • fixtureVector‖^2) ≤
      0*(∫ z in cube (fun _ : Fin 3 => 0) 1,
        ∑ a : Fin 3, ∑ i : KWRegularityImports.Slot,
        (spatialCoordDeriv (fun q => affineField q i) z a)^2)) := by
  rw [affineField_deviation]
  norm_num

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-rka-300-fe974b/src/NormControlsRKA.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices
namespace HRKRKA300

noncomputable def allOnes : Fiber := (WithLp.equiv 2 _).symm (fun _ => 1)

theorem allOnes_norm_sq : ‖allOnes‖^2 = (24 : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [allOnes, Fintype.card_prod, KWRegularityImports.Slot]

theorem sup_norm_substitution_refuted : ¬ (‖allOnes‖^2 = (1 : ℝ)) := by
  rw [allOnes_norm_sq]
  norm_num

theorem zero_field_member : ContDiff ℝ 1 (fun _ : SpatialPoint => (0 : Fiber)) := contDiff_const

theorem zero_field_deviation (c : SpatialPoint) (ell : ℝ) :
    (∫ z in cube c ell,
      ‖(0 : Fiber) - ell ^ (-3 : ℤ) • (∫ _ in cube c ell, (0 : Fiber))‖^2) = 0 := by
  simp

theorem zero_field_derivative_energy (c : SpatialPoint) (ell : ℝ) :
    (∫ z in cube c ell, ∑ a : Fin 3, ∑ i : KWRegularityImports.Slot,
      (spatialCoordDeriv (fun _ : SpatialPoint => (0 : Fiber) i) z a)^2) = 0 := by
  simp [spatialCoordDeriv]

end HRKRKA300

/- Literal accepted auxiliary source: work/parallel-kw/hrk-mixed-307-27125e/src/Integration307.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices HRKRKA300
namespace HRKMixed307

noncomputable def point (x y z : ℝ) : SpatialPoint := ![x,y,z]

theorem point_continuous {X : Type*} [TopologicalSpace X]
    {a b d : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) :
    Continuous (fun x => point (a x) (b x) (d x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa [point] using ha
  · simpa [point] using hb
  · simpa [point] using hd

theorem point_coordinates (q : SpatialPoint) : point (q 0) (q 1) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

theorem spatial_deriv_fderiv (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (q : SpatialPoint) (a : Fin 3) :
    spatialCoordDeriv f q a = fderiv ℝ f q (Pi.single a 1) := by
  have h := ((hf.differentiable (by norm_num))
    (Function.update q a (q a))).hasFDerivAt.comp_hasDerivAt
      (q a) (hasDerivAt_update q a (q a))
  simpa [spatialCoordDeriv] using h.deriv

theorem spatial_deriv_continuous (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (a : Fin 3) : Continuous (fun q => spatialCoordDeriv f q a) := by
  have h := (hf.continuous_fderiv (by norm_num)).clm_apply
    (continuous_const : Continuous (fun _ : SpatialPoint => Pi.single a (1 : ℝ)))
  simpa only [spatial_deriv_fderiv f hf] using h

theorem interval_real_volume (c ell : ℝ) (hell : 0 ≤ ell) :
    (volume (Icc c (c+ell))).toReal = ell := by
  simp [Real.volume_Icc, ENNReal.toReal_ofReal hell]

theorem cube_real_volume {n : ℕ} (c : Fin n → ℝ) (ell : ℝ) (hell : 0 ≤ ell) :
    (volume (cube c ell)).toReal = ell^n := by
  rw [cube_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal hell]

theorem interval_to_set (c ell : ℝ) (hell : 0 ≤ ell) (g : ℝ → ℝ) :
    (∫ t in c..c+ell, g t) = ∫ t in Icc c (c+ell), g t := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem swap_intervals (a b ell : ℝ) (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) :
    (∫ x in Icc a (a+ell), ∫ y in Icc b (b+ell), g x y) =
      ∫ y in Icc b (b+ell), ∫ x in Icc a (a+ell), g x y := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem cube_integral_three (g : SpatialPoint → ℝ) (hg : Continuous g)
    (c : SpatialPoint) (ell : ℝ) :
    (∫ q in cube c ell, g q) =
      ∫ x in Icc (c 0) (c 0+ell), ∫ y in Icc (c 1) (c 1+ell),
        ∫ z in Icc (c 2) (c 2+ell), g (point x y z) := by
  rw [cube_fubini_step c ell g (cube_integrable g hg c ell)]
  apply integral_congr_ae
  filter_upwards with x
  have hc : Continuous (fun v : Fin 2 → ℝ => g (Fin.cons x v)) := by
    apply hg.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact continuous_apply j
  rw [cube_fubini_step _ ell _ (cube_integrable _ hc _ ell)]
  apply integral_congr_ae
  filter_upwards with y
  have hd : Continuous (fun v : Fin 1 → ℝ => g (Fin.cons x (Fin.cons y v))) := by
    apply hg.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_apply 0
  rw [cube_fubini_step _ ell _ (cube_integrable _ hd _ ell)]
  apply integral_congr_ae
  filter_upwards with z
  have he : (fun v : Fin 0 → ℝ => g (Fin.cons x (Fin.cons y (Fin.cons z v)))) =
      (fun _ => g (point x y z)) := by
    funext v
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [he, integral_const]
  simp [measureReal_def, cube_volume]

end HRKMixed307

/- Literal accepted auxiliary source: work/parallel-kw/hrk-mixed-307-27125e/src/Normalization307.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices HRKRKA300
namespace HRKMixed307

@[simp] theorem point_zero (x y z : ℝ) : point x y z 0 = x := rfl
@[simp] theorem point_one (x y z : ℝ) : point x y z 1 = y := rfl
@[simp] theorem point_two (x y z : ℝ) : point x y z 2 = z := rfl

theorem cube_coordinate_zero (h : ℝ → ℝ) (hh : Continuous h)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 ≤ ell) :
    (∫ q in cube c ell, h (q 0)) = ell^2 * ∫ x in Icc (c 0) (c 0+ell), h x := by
  rw [cube_integral_three (fun q => h (q 0)) (hh.comp (continuous_apply 0)) c ell]
  simp only [point_zero, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ]
  rw [interval_real_volume _ _ hell, interval_real_volume _ _ hell]
  simp only [integral_const_mul]
  ring

theorem cube_coordinate_two (h : ℝ → ℝ) (hh : Continuous h)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 ≤ ell) :
    (∫ q in cube c ell, h (q 2)) = ell^2 * ∫ z in Icc (c 2) (c 2+ell), h z := by
  rw [cube_integral_three (fun q => h (q 2)) (hh.comp (continuous_apply 2)) c ell]
  simp only [point_two, integral_const,
    smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [interval_real_volume _ _ hell, interval_real_volume _ _ hell]
  ring

theorem rotate_three (g : SpatialPoint → ℝ) (hg : Continuous g)
    (c : SpatialPoint) (ell : ℝ) :
    (∫ y in Icc (c 1) (c 1+ell), ∫ z in Icc (c 2) (c 2+ell),
      ∫ x in Icc (c 0) (c 0+ell), g (point x y z)) =
    ∫ x in Icc (c 0) (c 0+ell), ∫ y in Icc (c 1) (c 1+ell),
      ∫ z in Icc (c 2) (c 2+ell), g (point x y z) := by
  calc
    _ = ∫ y in Icc (c 1) (c 1+ell), ∫ x in Icc (c 0) (c 0+ell),
        ∫ z in Icc (c 2) (c 2+ell), g (point x y z) := by
      apply integral_congr_ae
      filter_upwards with y
      apply swap_intervals
      exact hg.comp (point_continuous continuous_snd continuous_const continuous_fst)
    _ = _ := by
      apply swap_intervals
      apply continuous_parametric_integral_of_continuous _ isCompact_Icc
      exact hg.comp (point_continuous (continuous_snd.comp continuous_fst)
        (continuous_fst.comp continuous_fst) continuous_snd)

theorem mixed_zero_integral (g : SpatialPoint → ℝ) (hg : Continuous g)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 ≤ ell) :
    (∫ y in cube c ell, ∫ z in cube c ell,
      ∫ t in Icc (c 0) (c 0+ell), g (point t (z 1) (z 2))) =
      ell^4 * ∫ q in cube c ell, g q := by
  have hi : Continuous (fun z : SpatialPoint =>
      ∫ t in Icc (c 0) (c 0+ell), g (point t (z 1) (z 2))) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact hg.comp (point_continuous continuous_snd
      ((continuous_apply 1).comp continuous_fst) ((continuous_apply 2).comp continuous_fst))
  rw [integral_const]
  simp only [smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [cube_real_volume _ _ hell, cube_integral_three _ hi c ell]
  simp only [point_zero, point_one, point_two]
  rw [integral_const]
  simp only [smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [interval_real_volume _ _ hell, rotate_three g hg c ell,
    ← cube_integral_three g hg c ell]
  ring

theorem mixed_one_integral (g : SpatialPoint → ℝ) (hg : Continuous g)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 ≤ ell) :
    (∫ y in cube c ell, ∫ z in cube c ell,
      ∫ t in Icc (c 1) (c 1+ell), g (point (y 0) t (z 2))) =
      ell^4 * ∫ q in cube c ell, g q := by
  have hz (x : ℝ) : Continuous (fun z : ℝ =>
      ∫ t in Icc (c 1) (c 1+ell), g (point x t z)) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact hg.comp (point_continuous continuous_const continuous_snd continuous_fst)
  have hx : Continuous (fun x : ℝ => ∫ z in Icc (c 2) (c 2+ell),
      ∫ t in Icc (c 1) (c 1+ell), g (point x t z)) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact hg.comp (point_continuous (continuous_fst.comp continuous_fst)
      continuous_snd (continuous_snd.comp continuous_fst))
  calc
    _ = ∫ y in cube c ell, ell^2 * (∫ z in Icc (c 2) (c 2+ell),
        ∫ t in Icc (c 1) (c 1+ell), g (point (y 0) t z)) := by
      apply integral_congr_ae
      filter_upwards with y
      exact cube_coordinate_two _ (hz (y 0)) c ell hell
    _ = ell^2 * (ell^2 * (∫ x in Icc (c 0) (c 0+ell),
        ∫ z in Icc (c 2) (c 2+ell), ∫ t in Icc (c 1) (c 1+ell),
          g (point x t z))) := by
      rw [integral_const_mul, cube_coordinate_zero _ hx c ell hell]
    _ = ell^4 * (∫ x in Icc (c 0) (c 0+ell),
        ∫ t in Icc (c 1) (c 1+ell), ∫ z in Icc (c 2) (c 2+ell),
          g (point x t z)) := by
      have hs : (∫ x in Icc (c 0) (c 0+ell),
          ∫ z in Icc (c 2) (c 2+ell), ∫ t in Icc (c 1) (c 1+ell),
            g (point x t z)) =
          ∫ x in Icc (c 0) (c 0+ell),
          ∫ t in Icc (c 1) (c 1+ell), ∫ z in Icc (c 2) (c 2+ell),
            g (point x t z) := by
        apply integral_congr_ae
        filter_upwards with x
        apply swap_intervals
        exact hg.comp (point_continuous continuous_const continuous_snd continuous_fst)
      rw [hs]
      ring
    _ = _ := by rw [← cube_integral_three g hg c ell]

theorem mixed_two_integral (g : SpatialPoint → ℝ) (hg : Continuous g)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 ≤ ell) :
    (∫ y in cube c ell, ∫ z in cube c ell,
      ∫ t in Icc (c 2) (c 2+ell), g (point (y 0) (y 1) t)) =
      ell^4 * ∫ q in cube c ell, g q := by
  have hi : Continuous (fun y : SpatialPoint =>
      ∫ t in Icc (c 2) (c 2+ell), g (point (y 0) (y 1) t)) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact hg.comp (point_continuous ((continuous_apply 0).comp continuous_fst)
      ((continuous_apply 1).comp continuous_fst) continuous_snd)
  simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [cube_real_volume _ _ hell, integral_const_mul, cube_integral_three _ hi c ell]
  simp only [point_zero, point_one, point_two, integral_const,
    smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [interval_real_volume _ _ hell]
  simp only [integral_const_mul]
  rw [← cube_integral_three g hg c ell]
  ring

end HRKMixed307

/- Literal accepted auxiliary source: work/parallel-kw/hrk-mixed-307-27125e/src/Mixed307.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices HRKRKA300
namespace HRKMixed307

theorem update_point_zero (x y z t : ℝ) :
    Function.update (point x y z) 0 t = point t y z := by
  ext i
  fin_cases i <;> simp [point, Function.update_apply]

theorem update_point_one (x y z t : ℝ) :
    Function.update (point x y z) 1 t = point x t z := by
  ext i
  fin_cases i <;> simp [point, Function.update_apply]

theorem update_point_two (x y z t : ℝ) :
    Function.update (point x y z) 2 t = point x y t := by
  ext i
  fin_cases i <;> simp [point, Function.update_apply]

theorem mixed_pointwise (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) (y z : SpatialPoint)
    (hy : y ∈ cube c ell) (hz : z ∈ cube c ell) :
    (f y-f z)^2 ≤ 3*ell *
      ((∫ t in Icc (c 0) (c 0+ell),
        (spatialCoordDeriv f (point t (z 1) (z 2)) 0)^2) +
       (∫ t in Icc (c 1) (c 1+ell),
        (spatialCoordDeriv f (point (y 0) t (z 2)) 1)^2) +
       (∫ t in Icc (c 2) (c 2+ell),
        (spatialCoordDeriv f (point (y 0) (y 1) t) 2)^2)) := by
  have hyi := (cube_mem_iff c y ell).mp hy
  have hzi := (cube_mem_iff c z ell).mp hz
  have h0 := coordinate_pair_square f hf (point (z 0) (z 1) (z 2)) c 0 ell
    (z 0) (y 0) hell (hzi 0) (hyi 0)
  have h1 := coordinate_pair_square f hf (point (y 0) (z 1) (z 2)) c 1 ell
    (z 1) (y 1) hell (hzi 1) (hyi 1)
  have h2 := coordinate_pair_square f hf (point (y 0) (y 1) (z 2)) c 2 ell
    (z 2) (y 2) hell (hzi 2) (hyi 2)
  simp only [update_point_zero, interval_to_set _ _ hell.le] at h0
  rw [point_coordinates] at h0
  simp only [update_point_one, interval_to_set _ _ hell.le] at h1
  simp only [update_point_two, interval_to_set _ _ hell.le, point_coordinates] at h2
  have ht := three_step_square (f z) (f (point (y 0) (z 1) (z 2)))
    (f (point (y 0) (y 1) (z 2))) (f y)
  nlinarith only [h0,h1,h2,ht]

theorem double_cube_mono (F G : SpatialPoint → SpatialPoint → ℝ)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (c : SpatialPoint) (ell : ℝ)
    (h : ∀ y ∈ cube c ell, ∀ z ∈ cube c ell, F y z ≤ G y z) :
    (∫ y in cube c ell, ∫ z in cube c ell, F y z) ≤
      ∫ y in cube c ell, ∫ z in cube c ell, G y z := by
  apply setIntegral_mono_on
    (cube_integrable _ (continuous_parametric_integral_of_continuous hF (cube_compact c ell)) c ell)
    (cube_integrable _ (continuous_parametric_integral_of_continuous hG (cube_compact c ell)) c ell)
    (cube_compact c ell).measurableSet
  intro y hy
  exact setIntegral_mono_on
    (cube_integrable _ (hF.comp (continuous_const.prodMk continuous_id)) c ell)
    (cube_integrable _ (hG.comp (continuous_const.prodMk continuous_id)) c ell)
    (cube_compact c ell).measurableSet (h y hy)

theorem scalar_mixed_integral (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) :
    (∫ y in cube c ell, ∫ z in cube c ell, (f y-f z)^2) ≤
      3*ell^5 * ∫ q in cube c ell, ∑ a : Fin 3, (spatialCoordDeriv f q a)^2 := by
  let g : Fin 3 → SpatialPoint → ℝ := fun a q => (spatialCoordDeriv f q a)^2
  have hg (a : Fin 3) : Continuous (g a) := (spatial_deriv_continuous f hf a).pow 2
  let I0 : SpatialPoint → SpatialPoint → ℝ := fun _ z =>
    ∫ t in Icc (c 0) (c 0+ell), g 0 (point t (z 1) (z 2))
  let I1 : SpatialPoint → SpatialPoint → ℝ := fun y z =>
    ∫ t in Icc (c 1) (c 1+ell), g 1 (point (y 0) t (z 2))
  let I2 : SpatialPoint → SpatialPoint → ℝ := fun y _ =>
    ∫ t in Icc (c 2) (c 2+ell), g 2 (point (y 0) (y 1) t)
  have hI0 : Continuous (Function.uncurry I0) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact (hg 0).comp (point_continuous continuous_snd
      ((continuous_apply 1).comp (continuous_snd.comp continuous_fst))
      ((continuous_apply 2).comp (continuous_snd.comp continuous_fst)))
  have hI1 : Continuous (Function.uncurry I1) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact (hg 1).comp (point_continuous
      ((continuous_apply 0).comp (continuous_fst.comp continuous_fst)) continuous_snd
      ((continuous_apply 2).comp (continuous_snd.comp continuous_fst)))
  have hI2 : Continuous (Function.uncurry I2) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact (hg 2).comp (point_continuous
      ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))
      ((continuous_apply 1).comp (continuous_fst.comp continuous_fst)) continuous_snd)
  have hbound := double_cube_mono (fun y z => (f y-f z)^2)
    (fun y z => 3*ell*(I0 y z+I1 y z+I2 y z))
    (((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).pow 2)
    (continuous_const.mul ((hI0.add hI1).add hI2)) c ell
    (fun y hy z hz => mixed_pointwise f hf c ell hell y z hy hz)
  have hs (y : SpatialPoint) :
      (∫ z in cube c ell, 3*ell*(I0 y z+I1 y z+I2 y z)) =
        3*ell*((∫ z in cube c ell, I0 y z) + (∫ z in cube c ell, I1 y z) +
          (∫ z in cube c ell, I2 y z)) := by
    have hi0 : IntegrableOn (fun z => I0 y z) (cube c ell) :=
      cube_integrable _ (hI0.comp
        ((continuous_const : Continuous (fun _ : SpatialPoint => y)).prodMk continuous_id)) c ell
    have hi1 : IntegrableOn (fun z => I1 y z) (cube c ell) :=
      cube_integrable _ (hI1.comp (continuous_const.prodMk continuous_id)) c ell
    have hi2 : IntegrableOn (fun z => I2 y z) (cube c ell) :=
      cube_integrable _ (hI2.comp (continuous_const.prodMk continuous_id)) c ell
    have hi01 : IntegrableOn (fun z => I0 y z+I1 y z) (cube c ell) := hi0.add hi1
    rw [integral_const_mul, integral_add hi01 hi2, integral_add hi0 hi1]
  have ho0 : IntegrableOn (fun y => ∫ z in cube c ell, I0 y z) (cube c ell) := cube_integrable _
    (continuous_parametric_integral_of_continuous hI0 (cube_compact c ell)) c ell
  have ho1 : IntegrableOn (fun y => ∫ z in cube c ell, I1 y z) (cube c ell) := cube_integrable _
    (continuous_parametric_integral_of_continuous hI1 (cube_compact c ell)) c ell
  have ho2 : IntegrableOn (fun y => ∫ z in cube c ell, I2 y z) (cube c ell) := cube_integrable _
    (continuous_parametric_integral_of_continuous hI2 (cube_compact c ell)) c ell
  have ho01 : IntegrableOn (fun y => (∫ z in cube c ell, I0 y z) +
      ∫ z in cube c ell, I1 y z) (cube c ell) := ho0.add ho1
  have he : (∫ y in cube c ell, ∫ z in cube c ell,
      3*ell*(I0 y z+I1 y z+I2 y z)) =
        3*ell^5 * ∫ q in cube c ell, ∑ a : Fin 3, g a q := by
    simp only [hs]
    rw [integral_const_mul, integral_add ho01 ho2, integral_add ho0 ho1]
    change 3*ell*((∫ y in cube c ell, ∫ z in cube c ell,
      ∫ t in Icc (c 0) (c 0+ell), g 0 (point t (z 1) (z 2))) +
      (∫ y in cube c ell, ∫ z in cube c ell,
      ∫ t in Icc (c 1) (c 1+ell), g 1 (point (y 0) t (z 2))) +
      (∫ y in cube c ell, ∫ z in cube c ell,
      ∫ t in Icc (c 2) (c 2+ell), g 2 (point (y 0) (y 1) t))) = _
    rw [mixed_zero_integral _ (hg 0) c ell hell.le,
      mixed_one_integral _ (hg 1) c ell hell.le, mixed_two_integral _ (hg 2) c ell hell.le]
    have hsum : (∫ q in cube c ell, ∑ a : Fin 3, g a q) =
        (∫ q in cube c ell, g 0 q) + (∫ q in cube c ell, g 1 q) +
          (∫ q in cube c ell, g 2 q) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change (∫ q in cube c ell, g 0 q+(g 1 q+g 2 q)) = _
      have h12 : IntegrableOn (fun q => g 1 q+g 2 q) (cube c ell) :=
        (cube_integrable _ (hg 1) c ell).add (cube_integrable _ (hg 2) c ell)
      rw [integral_add (cube_integrable _ (hg 0) c ell) h12,
        integral_add (cube_integrable _ (hg 1) c ell) (cube_integrable _ (hg 2) c ell)]
      ring
    rw [hsum]
    ring
  rw [he] at hbound
  exact hbound

end HRKMixed307

/- Literal accepted auxiliary source: work/parallel-kw/hrk-join-304-4c6e29/src/MeanJoin.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices HRKRKA300
namespace HRKJoin304

theorem cube_square_sub {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (c : Fin n → ℝ) (ell k : ℝ) :
    (∫ z in cube c ell, (f z-k)^2) =
      (∫ z in cube c ell, (f z)^2) - 2*k*(∫ z in cube c ell, f z) +
        (volume (cube c ell)).toReal*k^2 := by
  have hs := cube_integrable (fun z => (f z)^2) (hf.pow 2) c ell
  have hl := cube_integrable (fun z => (2*k)*f z) (continuous_const.mul hf) c ell
  have hk := cube_integrable (fun _ => k^2) continuous_const c ell
  have hsub : IntegrableOn (fun z => (f z)^2 - (2*k)*f z) (cube c ell) := hs.sub hl
  calc
    (∫ z in cube c ell, (f z-k)^2) =
        ∫ z in cube c ell, ((f z)^2 - (2*k)*f z) + k^2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by ring)
    _ = _ := by
      rw [integral_add hsub hk, integral_sub hs hl, integral_const_mul,
        integral_const]
      simp [measureReal_def]

theorem cube_real_volume (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) :
    (volume (cube c ell)).toReal = ell^3 := by
  rw [cube_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal hell.le]

theorem cube_pointwise_mean_bound (f : SpatialPoint → ℝ) (hf : Continuous f)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) (k : ℝ) :
    (k-(ell^3)⁻¹*(∫ y in cube c ell, f y))^2 ≤
      (ell^3)⁻¹*(∫ y in cube c ell, (f y-k)^2) := by
  let m := (ell^3)⁻¹*(∫ y in cube c ell, f y)
  have hm : ell^3*m = ∫ y in cube c ell, f y := by
    dsimp [m]
    field_simp [ne_of_gt hell]
  have hz : 0 ≤ ∫ y in cube c ell, (f y-m)^2 :=
    integral_nonneg (fun y => sq_nonneg _)
  rw [cube_square_sub f hf c ell m, cube_real_volume c ell hell, ← hm] at hz
  change (k-m)^2 ≤ _
  rw [cube_square_sub f hf c ell k, cube_real_volume c ell hell, ← hm]
  rw [mul_comm ((ell^3)⁻¹), ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hell 3)).mpr
  nlinarith only [hz]

theorem cube_integrated_mean_bound (f : SpatialPoint → ℝ) (hf : Continuous f)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) :
    (∫ z in cube c ell, (f z-(ell^3)⁻¹*(∫ y in cube c ell, f y))^2) ≤
      (ell^3)⁻¹*(∫ z in cube c ell, ∫ y in cube c ell, (f y-f z)^2) := by
  have hp : Continuous (fun z : SpatialPoint =>
      ∫ y in cube c ell, (f y-f z)^2) :=
    continuous_parametric_integral_of_continuous
      (((hf.comp continuous_snd).sub (hf.comp continuous_fst)).pow 2)
      (cube_compact c ell)
  have hi := setIntegral_mono_on
    (cube_integrable _ ((hf.sub continuous_const).pow 2) c ell)
    (cube_integrable _ (continuous_const.mul hp) c ell)
    (cube_compact c ell).measurableSet
    (fun z _ => cube_pointwise_mean_bound f hf c ell hell (f z))
  simpa only [integral_const_mul] using hi

end HRKJoin304

/- Literal accepted auxiliary source: work/parallel-kw/hrk-cell-312-f27509/src/Cell312.lean; only import lines removed. -/
set_option autoImplicit false
open MeasureTheory Set KWA3StaticSlices HRKRKA300

namespace HRKCell312

/-- The literal Euclidean 24-slot fibre, without importing Statement170. -/
abbrev Slot := KWRegularityImports.Slot
abbrev SlotValue := EuclideanSpace ℝ Slot

theorem scalar_cell_poincare (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) :
    (∫ z in cube c ell, (f z-(ell^3)⁻¹*(∫ y in cube c ell, f y))^2) ≤
      3*ell^2 * ∫ z in cube c ell, ∑ a : Fin 3, (spatialCoordDeriv f z a)^2 := by
  have hm := HRKJoin304.cube_integrated_mean_bound f hf.continuous c ell hell
  have hd := HRKMixed307.scalar_mixed_integral f hf c ell hell
  have h := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (pow_nonneg hell.le 3))
  have he : (ell^3)⁻¹*(3*ell^5) = 3*ell^2 := by
    field_simp [ne_of_gt hell]
    <;> ring
  rw [← mul_assoc, he] at h
  have hp : (∫ z in cube c ell, ∫ y in cube c ell, (f y-f z)^2) =
      ∫ z in cube c ell, ∫ y in cube c ell, (f z-f y)^2 := by
    apply integral_congr_ae
    filter_upwards with z
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [hp] at hm
  exact hm.trans h

theorem component_contDiff (w : SpatialPoint → SlotValue) (hw : ContDiff ℝ 1 w)
    (i : Slot) : ContDiff ℝ 1 (fun q => w q i) := by
  exact (EuclideanSpace.proj i : SlotValue →L[ℝ] ℝ).contDiff.comp hw

theorem vector_cube_integrable (w : SpatialPoint → SlotValue) (hw : Continuous w)
    (c : SpatialPoint) (ell : ℝ) : IntegrableOn w (cube c ell) :=
  hw.continuousOn.integrableOn_compact (cube_compact c ell)

theorem integral_component (w : SpatialPoint → SlotValue) (hw : Continuous w)
    (c : SpatialPoint) (ell : ℝ) (i : Slot) :
    (∫ z in cube c ell, w z) i = ∫ z in cube c ell, w z i := by
  exact ((EuclideanSpace.proj i).integral_comp_comm
    (vector_cube_integrable w hw c ell)).symm

theorem normalization (ell : ℝ) : ell ^ (-3 : ℤ) = (ell^3)⁻¹ := by
  rw [zpow_neg, zpow_ofNat]

theorem norm_square (v : SlotValue) : ‖v‖^2 = ∑ i : Slot, (v i)^2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 _ v

/-- The actual vector cell-average bound; all scalar energy terms are genuine
    derivatives of the globally C1 field. No extra analytic premise is introduced. -/
theorem rkA_cell_poincare (w : SpatialPoint → SlotValue) (hw : ContDiff ℝ 1 w)
    (c : SpatialPoint) (ell : ℝ) (hell : 0 < ell) :
    (∫ z in cube c ell,
      ‖w z - ell ^ (-3 : ℤ) • (∫ y in cube c ell, w y)‖^2) ≤
      3*ell^2 * ∫ z in cube c ell, ∑ a : Fin 3, ∑ i : Slot,
        (spatialCoordDeriv (fun q => w q i) z a)^2 := by
  classical
  let m : SlotValue := ell ^ (-3 : ℤ) • (∫ y in cube c ell, w y)
  have hm (i : Slot) : m i = (ell^3)⁻¹ * (∫ y in cube c ell, w y i) := by
    simp only [m, PiLp.smul_apply, smul_eq_mul, normalization,
      integral_component w hw.continuous c ell i]
  have hi (i : Slot) : IntegrableOn (fun z => (w z i-m i)^2) (cube c ell) :=
    cube_integrable _ (((component_contDiff w hw i).continuous.sub continuous_const).pow 2) c ell
  have hg (i : Slot) (a : Fin 3) :
      Continuous (fun z => (spatialCoordDeriv (fun q => w q i) z a)^2) :=
    (HRKMixed307.spatial_deriv_continuous _ (component_contDiff w hw i) a).pow 2
  have hgi (i : Slot) : IntegrableOn (fun z =>
      ∑ a : Fin 3, (spatialCoordDeriv (fun q => w q i) z a)^2) (cube c ell) :=
    cube_integrable _ (continuous_finset_sum _ (fun a _ => hg i a)) c ell
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    scalar_cell_poincare (fun q => w q i) (component_contDiff w hw i) c ell hell)
  have hl : (∫ z in cube c ell, ‖w z-m‖^2) =
      ∑ i : Slot, ∫ z in cube c ell, (w z i-m i)^2 := by
    simp only [norm_square, PiLp.sub_apply]
    exact integral_finset_sum _ (fun i _ => hi i)
  have hr : (∑ i : Slot, ∫ z in cube c ell,
      ∑ a : Fin 3, (spatialCoordDeriv (fun q => w q i) z a)^2) =
      ∫ z in cube c ell, ∑ a : Fin 3, ∑ i : Slot,
        (spatialCoordDeriv (fun q => w q i) z a)^2 := by
    rw [← integral_finset_sum _ (fun i _ => hgi i)]
    apply integral_congr_ae
    filter_upwards with z
    exact Finset.sum_comm
  change (∫ z in cube c ell, ‖w z-m‖^2) ≤ _
  rw [hl]
  simpa only [← hm, ← Finset.mul_sum, hr] using hs

/-- Consumer ascription expands the cube and uses the project carrier explicitly. -/
theorem rkA_cell_poincare_literal
    (w : KWA3StaticSlices.SpatialPoint → EuclideanSpace ℝ KWRegularityImports.Slot)
    (hw : ContDiff ℝ 1 w) (c : KWA3StaticSlices.SpatialPoint)
    (ell : ℝ) (hell : 0 < ell) :
    (∫ z in Set.pi Set.univ (fun a : Fin 3 => Set.Icc (c a) (c a+ell)),
      ‖w z - ell ^ (-3 : ℤ) •
        (∫ y in Set.pi Set.univ (fun a : Fin 3 => Set.Icc (c a) (c a+ell)), w y)‖^2) ≤
      3*ell^2 * ∫ z in Set.pi Set.univ (fun a : Fin 3 => Set.Icc (c a) (c a+ell)),
        ∑ a : Fin 3, ∑ i : KWRegularityImports.Slot,
          (KWA3StaticSlices.spatialCoordDeriv (fun q => w q i) z a)^2 :=
  rkA_cell_poincare w hw c ell hell

end HRKCell312
