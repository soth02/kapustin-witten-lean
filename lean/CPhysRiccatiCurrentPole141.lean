import CPhysDomainPoleJetBound122
import CPhysDomainAngularPoleBound123
import CPhysLiteralCurrentSquareBound127

set_option autoImplicit false
open Filter
open scoped BigOperators
namespace CPhysRiccatiCurrentPole141

theorem riccati_angular_identity (n : ℤ) (g : KWCPhys363.P) (h : ℝ) :
    (fun k : Fin 24 => (n : ℂ) * KWCPhys363.extend g h k -
      Complex.I * KWCPhys363.mv KWCPhys363.G (KWCPhys363.extend g h) k) =
    (-Complex.I) • KWCPhys363.angular n g h := by
  funext k
  simp only [KWCPhys363.angular, Pi.smul_apply, smul_eq_mul]
  calc
    _ = -(Complex.I * Complex.I) * (n : ℂ) * KWCPhys363.extend g h k -
        Complex.I * KWCPhys363.mv KWCPhys363.G (KWCPhys363.extend g h) k := by
      rw [Complex.I_mul_I]; ring
    _ = _ := by ring

theorem riccati_norm_sq_le (n : ℤ) (g : KWCPhys363.P) (h : ℝ) :
    ‖(fun k : Fin 24 => (n : ℂ) * KWCPhys363.extend g h k -
      Complex.I * KWCPhys363.mv KWCPhys363.G (KWCPhys363.extend g h) k)‖ ^ 2 ≤
      KWCPhys363.square (KWCPhys363.angular n g h) := by
  rw [riccati_angular_identity, norm_smul]
  simpa using CPhysLiteralCurrentSquareBound127.norm_sq_le_square
    (KWCPhys363.angular n g h)

theorem domain_riccati_current_pole_limit
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    Filter.Tendsto
      (fun h : ℝ =>
        let u : KWCPhys363.C24 := KWCPhys363.extend g h
        KWCPhys363.p h / (2 * h) * KWCPhys363.square u -
          h * (∑ k : Fin 24, starRingEnd ℂ (u k) *
            ((n : ℂ) * u k -
              Complex.I * KWCPhys363.mv KWCPhys363.G u k)).re)
      (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ)) := by
  let E : ℝ → KWCPhys363.C24 := fun h => KWCPhys363.extend g h
  let W : ℝ → KWCPhys363.C24 := fun h k =>
    (n : ℂ) * E h k - Complex.I * KWCPhys363.mv KWCPhys363.G (E h) k
  let Q : ℝ → ℝ := fun h => (∑ k : Fin 24, starRingEnd ℂ (E h k) * W h k).re
  let J : ℝ → ℝ := fun h => KWCPhys363.p h / (2 * h) *
    KWCPhys363.square (E h) - h * Q h
  change Tendsto J (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ))
  obtain ⟨CJ, hCJ, hjet⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  obtain ⟨CA, hCA, hang⟩ := CPhysDomainAngularPoleBound123.domain_angular_pole_bound n g hg
  let D : ℝ := 2 * CJ ^ 2 + 1152 * CJ * CA
  have bound (h : ℝ) (hh : (1 / 2 : ℝ) ≤ h) (ht : h < 1) :
      J h ^ 2 ≤ D * KWCPhys363.p h := by
    have hi : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
    have hp : 0 ≤ KWCPhys363.p h := by unfold KWCPhys363.p; nlinarith [hi.1]
    have hp1 : KWCPhys363.p h ≤ 1 := by unfold KWCPhys363.p; nlinarith [sq_nonneg h]
    have hh2 : h ^ 2 ≤ 1 := by nlinarith [hi.1]
    have hu : KWCPhys363.square (E h) ≤ CJ := (hjet h hi).1
    have hu0 := CPhysLiteralCurrentSquareBound127.square_nonneg (E h)
    have hw : ‖W h‖ ^ 2 ≤ CA * KWCPhys363.p h :=
      (riccati_norm_sq_le n g h).trans (hang h ⟨hi.1, ht.le⟩)
    have hq : Q h ^ 2 ≤ 576 * CJ * CA * KWCPhys363.p h := by
      calc
        Q h ^ 2 ≤ 576 * KWCPhys363.square (E h) * ‖W h‖ ^ 2 :=
          CPhysLiteralCurrentSquareBound127.pairing_sq_le (E h) (W h)
        _ ≤ 576 * CJ * (CA * KWCPhys363.p h) := by
          gcongr
        _ = _ := by ring
    have hquot0 : 0 ≤ KWCPhys363.p h / (2 * h) := div_nonneg hp (by linarith)
    have hquot : KWCPhys363.p h / (2 * h) ≤ KWCPhys363.p h := by
      apply (div_le_iff₀ (by linarith : 0 < 2 * h)).2
      nlinarith
    have ha0 : 0 ≤ KWCPhys363.p h / (2 * h) * KWCPhys363.square (E h) :=
      mul_nonneg hquot0 hu0
    have ha : KWCPhys363.p h / (2 * h) * KWCPhys363.square (E h) ≤
        KWCPhys363.p h * CJ := mul_le_mul hquot hu hu0 hp
    have ha2 : (KWCPhys363.p h / (2 * h) * KWCPhys363.square (E h)) ^ 2 ≤
        CJ ^ 2 * KWCPhys363.p h := by
      calc
        _ ≤ (KWCPhys363.p h * CJ) ^ 2 := pow_le_pow_left₀ ha0 ha 2
        _ = CJ ^ 2 * KWCPhys363.p h ^ 2 := by ring
        _ ≤ CJ ^ 2 * KWCPhys363.p h :=
          mul_le_mul_of_nonneg_left (by nlinarith : KWCPhys363.p h ^ 2 ≤ KWCPhys363.p h)
            (sq_nonneg CJ)
    have hb2 : (h * Q h) ^ 2 ≤ 576 * CJ * CA * KWCPhys363.p h := by
      calc
        _ = h ^ 2 * Q h ^ 2 := mul_pow _ _ _
        _ ≤ 1 * (576 * CJ * CA * KWCPhys363.p h) :=
          mul_le_mul hh2 hq (sq_nonneg _) (by norm_num)
        _ = _ := one_mul _
    dsimp only [J]
    nlinarith [sq_nonneg (KWCPhys363.p h / (2 * h) * KWCPhys363.square (E h) + h * Q h)]
  have hhalf : ∀ᶠ h : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), (1 / 2 : ℝ) ≤ h :=
    (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ h : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
      J h ^ 2 ≤ D * KWCPhys363.p h := by
    filter_upwards [hhalf, self_mem_nhdsWithin] with h hh ht
    exact bound h hh ht
  have hb : Tendsto (fun h : ℝ => Real.sqrt (D * KWCPhys363.p h))
      (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ)) := by
    have hc : Continuous (fun h : ℝ => Real.sqrt (D * KWCPhys363.p h)) := by
      unfold KWCPhys363.p
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)) ≤ nhds 1)
    simpa [KWCPhys363.p] using ht
  have hlo : Tendsto (fun h : ℝ => -Real.sqrt (D * KWCPhys363.p h))
      (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ)) := by
    simpa using hb.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hb
    (he.mono fun h hh => (abs_le.mp (Real.abs_le_sqrt hh)).1)
    (he.mono fun h hh => (abs_le.mp (Real.abs_le_sqrt hh)).2)
end CPhysRiccatiCurrentPole141
