import CPhysOriginalFourierRadialEuler093
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open scoped ContDiff

namespace CPhysOriginalFourierCompactBounds099

/-- CJB099: on every compact log-radius window `[lo, hi]`, ONE constant `C ≥ 1`
bounds the public Pi norms of the original Fourier profile `prof v n t h` and of
the literal coordinate `radialDeriv v n t h`, uniformly over every legal height
`h ∈ (0,1]` (pole `h = 1` included). `C` may depend on `v, n, lo, hi`.
Proof: continuous Cartesian representatives on `ℝ × ℝ` through the SAME `t = 0`
average `F0` (ASM smoothness), compact image boundedness on
`Icc lo hi ×ˢ Icc 0 1`, then RSM/RDE identification at legal heights. No height
derivative is taken anywhere. -/
theorem original_profile_radial_bounded_on_compact
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (lo hi : ℝ) (hlohi : lo < hi) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ t ∈ Set.Icc lo hi, ∀ h : KWCPhys363.Height,
        ‖KWCPhys363.prof v n t h‖ ≤ C ∧
        ‖KWCPhys363.radialDeriv v n t (h : ℝ)‖ ≤ C := by
  -- generic compactness step over an opaque smooth Cartesian field
  have key : ∀ F : KWCPhys363.Cartesian → KWCPhys363.C24,
      ContDiff ℝ (∞ : WithTop ℕ∞) F →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Set.Icc lo hi, ∀ h : KWCPhys363.Height,
        ‖Real.exp (t / 2) • F (Real.exp t • KWCPhys363.spherePoint h 0)‖ ≤ C ∧
        ‖(1 / 2 : ℝ) • (Real.exp (t / 2) • F (Real.exp t • KWCPhys363.spherePoint h 0)) +
          Real.exp (t / 2) • (fderiv ℝ F (Real.exp t • KWCPhys363.spherePoint h 0)
            (Real.exp t • KWCPhys363.spherePoint h 0))‖ ≤ C := by
    intro F hF
    let X : ℝ × ℝ → KWCPhys363.Cartesian := fun p =>
      Real.exp p.1 • ![Real.sqrt (1 - p.2 ^ 2) * Real.cos 0,
        Real.sqrt (1 - p.2 ^ 2) * Real.sin 0, p.2]
    have hvec : Continuous (fun p : ℝ × ℝ => (![Real.sqrt (1 - p.2 ^ 2) * Real.cos 0,
        Real.sqrt (1 - p.2 ^ 2) * Real.sin 0, p.2] : KWCPhys363.Cartesian)) := by
      refine continuous_pi (fun i => ?_)
      fin_cases i
      · show Continuous fun p : ℝ × ℝ => Real.sqrt (1 - p.2 ^ 2) * Real.cos 0
        exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))).mul
          continuous_const
      · show Continuous fun p : ℝ × ℝ => Real.sqrt (1 - p.2 ^ 2) * Real.sin 0
        exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))).mul
          continuous_const
      · show Continuous fun p : ℝ × ℝ => p.2
        exact continuous_snd
    have hX : Continuous X := (Real.continuous_exp.comp continuous_fst).smul hvec
    have hE : Continuous (fun p : ℝ × ℝ => Real.exp (p.1 / 2)) :=
      Real.continuous_exp.comp (continuous_fst.div_const 2)
    let V : ℝ × ℝ → KWCPhys363.C24 := fun p => Real.exp (p.1 / 2) • F (X p)
    have hV : Continuous V := hE.smul (hF.continuous.comp hX)
    let W : ℝ × ℝ → KWCPhys363.C24 := fun p =>
      (1 / 2 : ℝ) • V p + Real.exp (p.1 / 2) • (fderiv ℝ F (X p) (X p))
    have hFd : Continuous (fderiv ℝ F) :=
      hF.continuous_fderiv (by simp)
    have hW : Continuous W :=
      (continuous_const.smul hV).add (hE.smul (Continuous.clm_apply (hFd.comp hX) hX))
    have hK : IsCompact (Set.Icc lo hi ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
    obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hW.continuousOn
    refine ⟨max 1 (max C1 C2), le_max_left _ _, fun t ht h => ?_⟩
    have hmem : (t, (h : ℝ)) ∈ Set.Icc lo hi ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨ht, Set.Ioc_subset_Icc_self h.2⟩
    have b1 : ‖V (t, (h : ℝ))‖ ≤ C1 := hC1 _ hmem
    have b2 : ‖W (t, (h : ℝ))‖ ≤ C2 := hC2 _ hmem
    exact ⟨b1.trans ((le_max_left C1 C2).trans (le_max_right _ _)),
      b2.trans ((le_max_right C1 C2).trans (le_max_right _ _))⟩
  -- the SAME normalized `t = 0` Cartesian average F0 of ASM/RDE (verbatim)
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
  have hF0 : ContDiff ℝ (∞ : WithTop ℕ∞) F0 := by
    have h0 := CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
    dsimp only at h0
    exact h0
  obtain ⟨C, hC1, hC⟩ := key F0 hF0
  refine ⟨C, hC1, fun t ht h => ?_⟩
  -- RSM: profile = exp(t/2) • F0(exp t • spherePoint h 0), at every legal h
  have hval : KWCPhys363.prof v n t h =
      Real.exp (t / 2) • F0 (Real.exp t • KWCPhys363.spherePoint h 0) :=
    (CPhysOriginalFourierLogRadius078.profile_dilation_identity v hv n t h).trans
      (Complex.coe_smul _ _)
  -- RDE: literal radialDeriv = Euler vector, pole h = 1 included
  have hR : KWCPhys363.radialDeriv v n t (h : ℝ) =
      (1 / 2 : ℝ) • KWCPhys363.prof v n t h +
        Real.exp (t / 2) • (fderiv ℝ F0 (Real.exp t • KWCPhys363.spherePoint h 0)
          (Real.exp t • KWCPhys363.spherePoint h 0)) :=
    CPhysOriginalFourierRadialEuler093.original_radialDeriv_eq_euler v hv n t h
  rw [hR, hval]
  exact hC t ht h

end CPhysOriginalFourierCompactBounds099
