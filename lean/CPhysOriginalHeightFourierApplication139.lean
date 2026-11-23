import CPhysOriginalHeightFourier137

set_option autoImplicit false
open MeasureTheory
open scoped Matrix
namespace CPhysOriginalHeightFourierApplication139

theorem original_height_fourier_application
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (t : ℝ) (h : KWCPhys363.Height) (hh : (h : ℝ) < 1) :
    let F : Fin 24 → ℝ → ℝ → ℝ := fun k u φ =>
      Real.exp (t / 2) *
        KWCPhys363.sourceValue v
          ((Real.exp t) •
            (![Real.sqrt (1 - u ^ 2) * Real.cos φ,
              Real.sqrt (1 - u ^ 2) * Real.sin φ, u] : KWCPhys363.Cartesian)) k
    KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ)
              (fun i : Fin 24 => (deriv (fun u : ℝ => F i u φ) (h : ℝ) : ℂ)) k)) := by
  exact CPhysOriginalHeightFourier137.original_height_fourier v hv n t h hh

theorem zero_core : KWA3SliceCore.SliceCore 0 := by
  have h0 : KWA3SliceCore.sliceValue (0 : KWA3StaticSlices.SliceCorrection) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact contDiff_const
  · rw [h0]; exact HasCompactSupport.zero
  · rw [h0]; intro z hz; simp [tsupport] at hz

theorem half_height_member : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num

theorem equator_excluded : ¬ ((0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) := by norm_num

theorem pole_strict_guard_excluded : ¬ ((1 : ℝ) < 1) := by norm_num

theorem constant_nonmember :
    ¬ KWA3SliceCore.SliceCore
      (((fun _ _ _ => 1), (fun _ _ _ => 0)) : KWA3StaticSlices.SliceCorrection) := by
  intro hc
  have hs : (0 : KWA3StaticSlices.SpatialPoint) ∈
      tsupport (KWA3SliceCore.sliceValue
        (((fun _ _ _ => 1), (fun _ _ _ => 0)) : KWA3StaticSlices.SliceCorrection)) := by
    apply subset_closure
    change KWA3SliceCore.sliceValue
      (((fun _ _ _ => 1), (fun _ _ _ => 0)) : KWA3StaticSlices.SliceCorrection)
        (0 : KWA3StaticSlices.SpatialPoint) ≠ 0
    intro he
    have he0 := congrFun (congrFun (congrArg Prod.fst he) (0 : Fin 4)) (0 : Fin 3)
    norm_num [KWA3SliceCore.sliceValue] at he0
  have hh := hc.2.2 hs
  norm_num [KWA3SliceCore.spatialH] at hh

-- Explicit satisfiable negative-mode specialization of the full export.
example := CPhysOriginalHeightFourier137.original_height_fourier
  0 zero_core (-3) (2 * Real.log 2) ⟨1 / 2, half_height_member⟩ (by norm_num)

end CPhysOriginalHeightFourierApplication139
