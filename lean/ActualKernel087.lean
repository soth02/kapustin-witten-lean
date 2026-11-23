/-
Packet 087, lane C.  The ACTUAL integral representation of the accepted finite
Fejer pair family `KWInteger084.Fejer084 N p` against the frozen packet-087
kernel `KWKernel087.K087` and the frame-corrected orbit `KWKernel087.O087`.

Nothing is redefined here: `Fejer084`, `P084`, `Xi084`, `K087`, `a087`, `O087`
are used exactly as frozen.  The scalar Fourier identity for `K087`
(lane A's finite-kernel identity) is NOT proved here: it enters every statement
that needs it as an EXPLICIT fully typed hypothesis `hfourier`, to be discharged
by the parent from lane A's actual theorem.  There is no axiom and no `sorry`.
-/
import KernelData087

set_option autoImplicit false

noncomputable section

namespace KWActualKernel087

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 0.  Continuity of the two frozen factors. -/

/-- Continuity of the accepted scalar phase along a continuous angle. -/
theorem continuous_phase087 {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous fun θ : ℝ => KWPole066.Phase066 (a θ) := by
  have h : Continuous fun θ : ℝ => Complex.exp (((a θ : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ha).mul continuous_const)
  exact h

/-- The frozen partial character sum is continuous in the angle. -/
theorem continuous_S087 (N : ℕ) : Continuous fun θ : ℝ => KWKernel087.S087 N θ := by
  have h : Continuous fun θ : ℝ =>
      ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 ((k : ℝ) * θ) :=
    continuous_finset_sum _ (fun k _ =>
      continuous_phase087 (continuous_const.mul continuous_id))
  exact h

/-- The frozen Fejer kernel is continuous in the angle. -/
theorem continuous_K087 (N : ℕ) : Continuous fun θ : ℝ => KWKernel087.K087 N θ := by
  have h : Continuous fun θ : ℝ =>
      ((N : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 N θ‖ ^ 2 :=
    continuous_const.mul (((continuous_S087 N).norm).pow 2)
  exact h

/-- The frozen frame-corrected orbit is the winding-`0` orbit integrand of the
accepted packet-084 lane B, hence continuous for an actual global core pair. -/
theorem orbit_eq_zero_integrand087 (p : Pair084) (z : SpatialPoint) :
    KWAverage084.orbitIntegrand084 0 (KWActual070.complexAt070 p.1 p.2) z
      = fun θ : ℝ => KWKernel087.O087 p θ z := by
  funext θ i
  show KWInteger084.Xi084 0 (-θ)
      (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)) i = _
  rw [KWAction084.xi084_apply]
  simp [KWKernel087.O087, KWPole066.Phase066]

/-- Continuity of the frozen frame-corrected orbit in the angle. -/
theorem continuous_O087 (p : Pair084) (hp : PairCore084 p) (z : SpatialPoint) :
    Continuous fun θ : ℝ => KWKernel087.O087 p θ z := by
  have hFc : Continuous (KWActual070.complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 hp.1 hp.2
  have h0 := KWAverage084.continuous_orbitIntegrand084 0
    (KWActual070.complexAt070 p.1 p.2) hFc z
  rw [orbit_eq_zero_integrand087 p z] at h0
  exact h0

/-! ## 1.  The integrability of the kernel-weighted orbit. -/

/-- **Supporting integrability.**  The frozen integrand `K087 N θ • O087 p θ z`
is interval integrable on the fixed window `0..2π` for every actual global core
pair.  No Fourier identity is used. -/
theorem orbit_integrable087 (N : ℕ) (p : Pair084)
    (hp : PairCore084 p) (z : SpatialPoint) :
    IntervalIntegrable (fun θ : ℝ => KWKernel087.K087 N θ • KWKernel087.O087 p θ z)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (((continuous_K087 N).smul (continuous_O087 p hp z))).intervalIntegrable 0 (2 * Real.pi)

/-! ## 2.  The pointwise fibre identity at a fixed angle. -/

/-- **Pointwise fibre identity.**  At every angle the triangular-weighted finite sum
of the frozen winding actions collapses, via the scalar Fourier identity for `K087`,
onto the kernel-weighted frame-corrected orbit.  The scalar identity is a HYPOTHESIS. -/
theorem kernel_pointwise087 (N : ℕ) (p : Pair084)
    (hfourier : ∀ t : ℝ, ((KWKernel087.K087 N t : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((KWKernel087.a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * t))
    (θ : ℝ) (z : SpatialPoint) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((KWKernel087.a087 N m : ℝ) : ℂ) •
          KWInteger084.Xi084 m (-θ)
            (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z))
      = KWKernel087.K087 N θ • KWKernel087.O087 p θ z := by
  classical
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, KWAction084.xi084_apply,
    KWKernel087.O087]
  rw [hfourier θ, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hm : ((m : ℝ) * (-θ)) = (-(m : ℝ) * θ) := by ring
  rw [hm]
  ring

/-! ## 3.  The actual integral representation. -/

/-- **Lane C item.**  The accepted finite Fejer pair family, reassembled through the
actual complexification, is EXACTLY the frozen Fejer-kernel average of the frozen
frame-corrected orbit.  The scalar Fourier identity for `K087` is an explicit
hypothesis `hfourier` supplied by the parent from lane A. -/
theorem complexAt_fejer_kernel087 (N : ℕ) (p : KWInteger084.Pair084)
    (hp : KWInteger084.PairCore084 p)
    (hfourier : ∀ t : ℝ, ((KWKernel087.K087 N t : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
          ((KWKernel087.a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * t))
    (z : SpatialPoint) :
    KWActual070.complexAt070 (KWInteger084.Fejer084 N p).1 (KWInteger084.Fejer084 N p).2 z
      = ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • KWKernel087.O087 p θ z := by
  classical
  have hFc : Continuous (KWActual070.complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 hp.1 hp.2
  -- every weighted summand is interval integrable on the fixed window
  have hint : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      IntervalIntegrable
        (fun θ : ℝ => ((KWKernel087.a087 N m : ℝ) : ℂ) •
          KWInteger084.Xi084 m (-θ)
            (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)))
        MeasureTheory.volume 0 (2 * Real.pi) := by
    intro m _
    exact (KWFinal084.hB1084 m (KWActual070.complexAt070 p.1 p.2) hFc z).smul
      ((KWKernel087.a087 N m : ℝ) : ℂ)
  -- the finite sum crosses the integral, then the pointwise identity closes the integrand
  have hsum : ∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • KWKernel087.O087 p θ z
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ θ in (0:ℝ)..(2 * Real.pi), ((KWKernel087.a087 N m : ℝ) : ℂ) •
            KWInteger084.Xi084 m (-θ)
              (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)) := by
    rw [← intervalIntegral.integral_finset_sum hint]
    exact intervalIntegral.integral_congr
      (fun θ _ => (kernel_pointwise087 N p hfourier θ z).symm)
  -- each weighted summand is exactly the weighted frozen average
  have key : ∀ m : ℤ,
      ((KWKernel087.a087 N m : ℝ) : ℂ) •
          KWInteger084.P084 m (KWActual070.complexAt070 p.1 p.2) z
        = ((2 * Real.pi)⁻¹ : ℝ) •
            ∫ θ in (0:ℝ)..(2 * Real.pi),
              ((KWKernel087.a087 N m : ℝ) : ℂ) •
                KWInteger084.Xi084 m (-θ)
                  (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)) := by
    intro m
    have h1 : (∫ θ in (0:ℝ)..(2 * Real.pi), ((KWKernel087.a087 N m : ℝ) : ℂ) •
          KWInteger084.Xi084 m (-θ)
            (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)))
        = ((KWKernel087.a087 N m : ℝ) : ℂ) •
            ∫ θ in (0:ℝ)..(2 * Real.pi), KWInteger084.Xi084 m (-θ)
              (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)) :=
      intervalIntegral.integral_smul _ _
    rw [h1]
    simp only [KWInteger084.P084]
    exact smul_comm _ _ _
  have ha : ∀ m : ℤ, (1 - |(m : ℝ)| / ((N : ℝ) + 1)) = KWKernel087.a087 N m := fun _ => rfl
  rw [KWFinal084.complexAt_fejer084 N p z, hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [ha m]
  exact key m

#print axioms continuous_K087
#print axioms continuous_O087
#print axioms orbit_integrable087
#print axioms kernel_pointwise087
#print axioms complexAt_fejer_kernel087

end KWActualKernel087
