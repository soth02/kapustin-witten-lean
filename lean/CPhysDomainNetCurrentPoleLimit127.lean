import CPhysLiteralCurrentSquareBound127
import CPhysDomainPoleJetBound122
import CPhysDomainConnectionPoleWeight132

set_option autoImplicit false
open scoped BigOperators
open Filter
namespace CPhysDomainNetCurrentPoleLimit127
theorem domain_net_current_pole_limit
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    Filter.Tendsto
      (fun h : ℝ =>
        let u : KWCPhys363.C24 := KWCPhys363.extend g h
        let f : KWCPhys363.C24 :=
          KWCPhys363.angular n g h +
            (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L u
        let Z : KWCPhys363.C24 :=
          KWCPhys363.mv (KWCPhys363.M h).transpose
            (KWCPhys363.mv (KWCPhys363.C h) f + KWCPhys363.mv (KWCPhys363.V0 h) u) -
            (1 / 2 : ℂ) • u
        (∑ k : Fin 24, starRingEnd ℂ (u k) *
          (((KWCPhys363.s h : ℂ) • KWCPhys363.mv KWCPhys363.X Z) k)).re)
      (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ)) := by
  let E : ℝ → KWCPhys363.C24 := fun h => KWCPhys363.extend g h
  let F : ℝ → KWCPhys363.C24 := fun h =>
    KWCPhys363.angular n g h + (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (E h)
  let J : ℝ → ℝ := fun h =>
    (∑ k : Fin 24, starRingEnd ℂ (E h k) *
      (((KWCPhys363.s h : ℂ) • KWCPhys363.mv KWCPhys363.X
        (KWCPhys363.mv (KWCPhys363.M h).transpose
          (KWCPhys363.mv (KWCPhys363.C h) (F h) +
            KWCPhys363.mv (KWCPhys363.V0 h) (E h)) - (1 / 2 : ℂ) • E h)) k)).re
  change Tendsto J (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ))
  obtain ⟨C, hC, hcurrent⟩ := CPhysLiteralCurrentSquareBound127.literal_current_square_bound
  obtain ⟨CJ, hCJ, hjet⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  obtain ⟨CF, hCF, hangular⟩ :=
    CPhysDomainConnectionPoleWeight132.domain_connection_angular_pole_bound n g hg
  let D : ℝ := C * (CJ * CF + CJ ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have bound (h : ℝ) (hh : (1 / 2 : ℝ) ≤ h) (ht : h < 1) :
      J h ^ 2 ≤ D * KWCPhys363.p h := by
    have hi : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
    have hp : 0 ≤ KWCPhys363.p h := by unfold KWCPhys363.p; nlinarith
    have hu : KWCPhys363.square (E h) ≤ CJ := (hjet h hi).1
    have hf : KWCPhys363.square (F h) ≤ CF * KWCPhys363.p h := hangular h hi
    have hu0 := CPhysLiteralCurrentSquareBound127.square_nonneg (E h)
    have hf0 := CPhysLiteralCurrentSquareBound127.square_nonneg (F h)
    have hprod : KWCPhys363.square (E h) * KWCPhys363.square (F h) ≤
        CJ * (CF * KWCPhys363.p h) := mul_le_mul hu hf hf0 hCJ
    have hsq : KWCPhys363.square (E h) ^ 2 ≤ CJ ^ 2 := by nlinarith
    calc
      J h ^ 2 ≤ C * (KWCPhys363.square (E h) * KWCPhys363.square (F h) +
          KWCPhys363.p h * KWCPhys363.square (E h) ^ 2) :=
        hcurrent h (E h) (F h) hh ht
      _ ≤ C * (CJ * (CF * KWCPhys363.p h) + KWCPhys363.p h * CJ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hprod (mul_le_mul_of_nonneg_left hsq hp)) hC
      _ = D * KWCPhys363.p h := by dsimp [D]; ring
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
end CPhysDomainNetCurrentPoleLimit127
