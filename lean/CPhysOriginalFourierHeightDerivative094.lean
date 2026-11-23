import CPhysOriginalFourierLogRadius078
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix Topology
namespace CPhysOriginalFourierHeightDerivative094

/-- The latitude chart `u ↦ [√(1-u²), 0, u]` has derivative `[-h/s(h), 0, 1]`
at every interior height `0 < h < 1`. -/
theorem chart_hasDerivAt (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun u : ℝ => (![Real.sqrt (1 - u ^ 2), 0, u] : KWCPhys363.Cartesian))
      ![-h / KWCPhys363.s h, 0, 1] h := by
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr hp
  have hq : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(↑2 * h ^ (2 - 1))) h :=
    (hasDerivAt_pow 2 h).const_sub 1
  have hsq : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
      (-(↑2 * h ^ (2 - 1)) / (2 * Real.sqrt (1 - h ^ 2))) h :=
    hq.sqrt hp.ne'
  have heq : -(↑2 * h ^ (2 - 1)) / (2 * Real.sqrt (1 - h ^ 2)) =
      -h / KWCPhys363.s h := by
    simp only [KWCPhys363.s, KWCPhys363.p]
    field_simp
    ring
  rw [heq] at hsq
  refine hasDerivAt_pi.2 (fun i => ?_)
  fin_cases i
  · simpa using hsq
  · simpa using (hasDerivAt_const h (0 : ℝ))
  · simpa using (hasDerivAt_id h)

/-- HDE vector export: the extended original profile has, at every interior
height, the derivative `exp(t/2) • (fderiv F0 x w)` of the SAME `t = 0`
normalized Cartesian average `F0`, along the dilated latitude direction `w`. -/
theorem original_profile_hasDerivAt_height_cartesian
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) (hh : (h : ℝ) < 1) :
    let F0 : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-n) α *
              KWCPhys363.mv (KWCPhys363.Uinv α)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue v
                    ((Real.exp 0) •
                      ![Real.cos α * z 0 - Real.sin α * z 1,
                        Real.sin α * z 0 + Real.cos α * z 1,
                        z 2]) i : ℂ)) k)))
    let x : KWCPhys363.Cartesian := Real.exp t • KWCPhys363.spherePoint h 0
    let w : KWCPhys363.Cartesian :=
      Real.exp t • ![-(h : ℝ) / KWCPhys363.s (h : ℝ), 0, 1]
    HasDerivAt (fun u : ℝ => KWCPhys363.extend (KWCPhys363.prof v n t) u)
      (Real.exp (t / 2) • (fderiv ℝ F0 x w)) (h : ℝ) := by
  intro F0 x w
  have h0 : 0 < (h : ℝ) := h.2.1
  -- accepted ASM066 export at t = 0: F0 is smooth, hence differentiable at x
  have hF0 : ContDiff ℝ (∞ : WithTop ℕ∞) F0 := by
    have := CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
    exact this
  have hdiff : DifferentiableAt ℝ F0 x :=
    hF0.differentiable (by norm_cast) x
  -- the dilated latitude curve and its derivative
  let z : ℝ → KWCPhys363.Cartesian := fun u =>
    Real.exp t • (![Real.sqrt (1 - u ^ 2), 0, u] : KWCPhys363.Cartesian)
  have hz : HasDerivAt z w (h : ℝ) :=
    (chart_hasDerivAt (h : ℝ) h0 hh).const_smul (Real.exp t)
  have hzx : x = z (h : ℝ) := by
    simp only [x, z, KWCPhys363.spherePoint]
    congr 1
    ext i
    fin_cases i <;> simp
  have hcomp : HasDerivAt (F0 ∘ z) (fderiv ℝ F0 x w) (h : ℝ) :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (h : ℝ) hz hzx
  have hmain : HasDerivAt (fun u : ℝ => Real.exp (t / 2) • F0 (z u))
      (Real.exp (t / 2) • (fderiv ℝ F0 x w)) (h : ℝ) :=
    hcomp.const_smul (Real.exp (t / 2))
  -- on the interior neighbourhood Ioo 0 1, the extension is the dilated average
  refine hmain.congr_of_eventuallyEq ?_
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (h : ℝ) := Ioo_mem_nhds h0 hh
  filter_upwards [hnhds] with u hu
  have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  simp only [KWCPhys363.extend, dif_pos hu']
  rw [CPhysOriginalFourierLogRadius078.profile_dilation_identity v hv n t ⟨u, hu'⟩,
    Complex.coe_smul]
  congr 1
  have hsp : Real.exp t • KWCPhys363.spherePoint ⟨u, hu'⟩ 0 = z u := by
    simp only [z, KWCPhys363.spherePoint]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hsp]

/-- HDE coordinate corollary: the literal coordinatewise `heightDeriv` of the
original profile is the same vector. -/
theorem original_heightDeriv_eq_cartesian
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) (hh : (h : ℝ) < 1) :
    let F0 : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-n) α *
              KWCPhys363.mv (KWCPhys363.Uinv α)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue v
                    ((Real.exp 0) •
                      ![Real.cos α * z 0 - Real.sin α * z 1,
                        Real.sin α * z 0 + Real.cos α * z 1,
                        z 2]) i : ℂ)) k)))
    let x : KWCPhys363.Cartesian := Real.exp t • KWCPhys363.spherePoint h 0
    let w : KWCPhys363.Cartesian :=
      Real.exp t • ![-(h : ℝ) / KWCPhys363.s (h : ℝ), 0, 1]
    KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ) =
      Real.exp (t / 2) • (fderiv ℝ F0 x w) := by
  intro F0 x w
  have H := original_profile_hasDerivAt_height_cartesian v hv n t h hh
  funext k
  exact ((hasDerivAt_pi.1 H) k).deriv

end CPhysOriginalFourierHeightDerivative094
