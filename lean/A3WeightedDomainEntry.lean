import EnergyFunctionals
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Literal weighted first-jet integral bounds on a finite physical height
window. This does not identify a Mazzeo--Witten operator domain and does not
transport physical energy from an aligned carrier. -/
noncomputable section
namespace KWA3WeightedDomainEntry
open KWTargetPerturbation KWTargetEnergy MeasureTheory
open KWStaticKWDerivatives (coordDeriv)
open scoped ENNReal

def scaledFieldJetSquare (A : Field) (p : Point) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3,
    ((A p i k)^2 + ∑ axis : Fin 4, (p 3 * coordDeriv (fun q => A q i k) p axis)^2)

def scaledFirstJetSquare (v : Correction) (p : Point) : ℝ :=
  scaledFieldJetSquare v.1 p + scaledFieldJetSquare v.2 p

def ordinaryWeightedDensity (lambda : ℝ) (v : Correction) (p : Point) : ℝ :=
  (p 3)^(-2*lambda-1) * scaledFirstJetSquare v p

def heightWindow (H : ℝ) : Set Point := halfSpace ∩ {p | p 3 ≤ H}

def ordinaryWeightedIntegral (lambda H : ℝ) (v : Correction) : ℝ≥0∞ :=
  ∫⁻ p in heightWindow H, ENNReal.ofReal (ordinaryWeightedDensity lambda v p)

theorem scaled_field_identity (A : Field) (p : Point) (hp : p ∈ halfSpace) :
    scaledFieldJetSquare A p = (p 3)^2 * fieldDensity A p := by
  have hy : p 3 ≠ 0 := ne_of_gt hp
  unfold scaledFieldJetSquare fieldDensity
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add,Finset.mul_sum]
  have hh : (p 3)^2 * (A p i k / p 3)^2 = (A p i k)^2 := by
    field_simp
  rw [hh]
  simp_rw [mul_pow]
  ring

theorem scaled_jet_identity (v : Correction) (p : Point) (hp : p ∈ halfSpace) :
    scaledFirstJetSquare v p = (p 3)^2 * density v p := by
  rw [scaledFirstJetSquare,scaled_field_identity _ p hp,scaled_field_identity _ p hp]
  unfold density
  ring

theorem density_identity (lambda : ℝ) (v : Correction) (p : Point) (hp : p ∈ halfSpace) :
    ordinaryWeightedDensity lambda v p = (p 3)^(1-2*lambda) * density v p := by
  rw [ordinaryWeightedDensity,scaled_jet_identity v p hp]
  calc
    _ = ((p 3)^(-2*lambda-1) * (p 3)^(2 : ℝ)) * density v p := by
      rw [Real.rpow_two]
      ring
    _ = _ := by
      rw [←Real.rpow_add hp]
      congr 2
      ring

theorem density_bound (lambda H : ℝ) (v : Correction)
    (hlambda : lambda ≤ 1/2) (p : Point) (hp : p ∈ heightWindow H) :
    ordinaryWeightedDensity lambda v p ≤ H^(1-2*lambda) * density v p := by
  rw [density_identity lambda v p hp.1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (le_of_lt hp.1) hp.2 (by linarith)) (density_nonneg v p)

/-- Exact finite-height domination by the original physical unweighted
energy squared. No measurable or smooth representative is assumed. -/
theorem integral_bound (lambda H : ℝ) (v : Correction)
    (hH : 0 < H) (hlambda : lambda ≤ 1/2) :
    ordinaryWeightedIntegral lambda H v ≤
      ENNReal.ofReal (H^(1-2*lambda)) * energySquared v := by
  have hwin : MeasurableSet (heightWindow H) :=
    ((isOpen_lt continuous_const (continuous_apply 3)).measurableSet).inter
      (measurableSet_le (measurable_pi_apply 3) measurable_const)
  calc
    _ ≤ ∫⁻ p in heightWindow H, ENNReal.ofReal (H^(1-2*lambda) * density v p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hwin] with p hp
      exact ENNReal.ofReal_le_ofReal (density_bound lambda H v hlambda p hp)
    _ = ENNReal.ofReal (H^(1-2*lambda)) *
        ∫⁻ p in heightWindow H, ENNReal.ofReal (density v p) := by
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hH.le _)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (H^(1-2*lambda)) * energySquared v := by
      apply mul_le_mul_left'
      exact lintegral_mono' (Measure.restrict_mono (Set.inter_subset_left) le_rfl) le_rfl

theorem energySquared_finite (v : Correction) (hv : FiniteEnergy v) : energySquared v < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have ht : energy v = ⊤ := by
    rw [energy,he,ENNReal.top_rpow_of_pos (by norm_num)]
  exact (ne_of_lt hv) ht

/-- The premise is physical FiniteEnergy v itself, not finite energy of its
aligned pullback. This proves a finite lintegral only, with no assertion of
measurability or identification with a weak-derivative operator domain. -/
theorem integral_finite (lambda H : ℝ) (v : Correction)
    (hH : 0 < H) (hlambda : lambda ≤ 1/2) (hv : FiniteEnergy v) :
    ordinaryWeightedIntegral lambda H v < ⊤ :=
  lt_of_le_of_lt (integral_bound lambda H v hH hlambda)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energySquared_finite v hv))

theorem iteration_exponent (nu : ℝ) : 1-2*(-1+nu/2) = 3-nu := by ring

theorem iteration_weight_entry (nu H : ℝ) (v : Correction)
    (hnu : nu < 1/2) (hH : 0 < H) (hv : FiniteEnergy v) :
    0 < 3-nu ∧
    ordinaryWeightedIntegral (-1+nu/2) H v ≤ ENNReal.ofReal (H^(3-nu)) * energySquared v ∧
    ordinaryWeightedIntegral (-1+nu/2) H v < ⊤ := by
  have hlambda : -1+nu/2 ≤ 1/2 := by linarith
  refine ⟨by linarith,?_,integral_finite _ H v hH hlambda hv⟩
  simpa only [iteration_exponent] using integral_bound (-1+nu/2) H v hH hlambda

end KWA3WeightedDomainEntry
