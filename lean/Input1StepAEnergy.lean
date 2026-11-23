import Input1CutCore072
import Input1CoreIBP021
import NablaCore
import Input1AngularBounds034
import ModelPotential717

set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717
open scoped ContDiff InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section
namespace Input1StepAEnergy

def collarError (θ : ℝ → ℝ) (u : Core) (p : Sphere) : ℝ :=
  ∑ j : Fin 3, ‖(deriv θ (tau p) * (tangentProjection p (sigma j)) 2) • u.val p‖ ^ 2

def higgsEnergy (eta : Core) (p : Sphere) : ℝ :=
  ∑ k : Fin 3, ‖diagonalAd (modelHiggs p.val k) (eta.val p)‖ ^ 2

theorem collar_integrable (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (u : Core) :
    Integrable (collarError θ u) area := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply continuous_finset_sum
  intro j _
  have hc : Continuous (fun p : Sphere => (tangentProjection p (sigma j)) 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (tangentProjection_continuous (sigma j))
  exact ((((hθ.continuous_deriv (by simp)).comp continuous_tau).mul hc).smul (core_continuous u)).norm.pow 2

theorem cut_core (u : Core) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ s : ℝ, s ≤ ε → θ s = 0) :
    ∃ eta : Core, (∀ p : Sphere, eta.val p = θ (tau p) • u.val p) ∧
      ∀ (p : Sphere) (j : Fin 3), 0 < tau p →
        nablaS eta p j = θ (tau p) • nablaS u p j +
          (deriv θ (tau p) * (tangentProjection p (sigma j)) 2) • u.val p := by
  obtain ⟨eta, hv, hd⟩ := Input1CutCore072.cut_core (ambientExtension u)
    (ambientExtension_smooth u).contDiffOn θ hθ ε hε hzero
  refine ⟨eta, fun p => ?_, fun p j hp => ?_⟩
  · simpa only [ambientExtension_restrict] using hv p
  · simpa only [ambientExtension_restrict] using hd p j hp

theorem cut_pair_square (c a : ℝ) (v w : V) :
    ‖c • w + a • v‖ ^ 2 =
      ⟪w, c • (c • w + a • v) + a • (c • v)⟫_ℝ + ‖a • v‖ ^ 2 := by
  simp only [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem core_green (u test : Core) (D : Fin 3 → Core)
    (hD : ∀ (j : Fin 3) (p : Sphere), (D j).val p = nablaS u p j) :
    (∫ p : Sphere, ∑ j : Fin 3, ⟪nablaS u p j, nablaS test p j⟫_ℝ ∂area) =
      -(∫ p : Sphere, ⟪∑ j : Fin 3, nablaS (D j) p j, test.val p⟫_ℝ ∂area) := by
  let h := fun j => Input1CoreIBP021.core_pairing_ibp_upper (D j) test j
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ) (fun j _ => (h j).2.2.2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have hrad (p : Sphere) : (∑ j : Fin 3, p.val j * ⟪(D j).val p, test.val p⟫_ℝ) = 0 := by
    have ht := congrArg (fun v : V => ⟪v, test.val p⟫_ℝ)
      (Input1FrameDifferential027.nablaS_tangent_contraction u p)
    simpa only [hD, sum_inner, real_inner_smul_left, inner_zero_left] using ht
  rw [← integral_finset_sum _ (fun j _ => (h j).2.2.1)] at he
  simp_rw [hrad, integral_zero, mul_zero] at he
  rw [← integral_finset_sum _ (fun j _ => (h j).1),
    ← integral_finset_sum _ (fun j _ => (h j).2.1)] at he
  simp_rw [hD] at he
  simp only [sum_inner]
  linarith

theorem point_skew (c : ℝ) (v : V) (a : Space) :
    ⟪diagonalAd a (diagonalAd a v), c • (c • v)⟫_ℝ =
      -‖diagonalAd a (c • v)‖ ^ 2 := by
  have h := Input1CoreSkew021.diagonalAd_skew a (diagonalAd a v) v
  simp only [real_inner_self_eq_norm_sq] at h
  simp only [real_inner_smul_right, Input1Localization043.ad_smul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination c^2 * h

/-- A local angular equation is sufficient on the part where the cutoff has nonzero value. -/
def localEquation (u : Core) (D : Fin 3 → Core) (θ : ℝ → ℝ) (lambda : ℝ) : Prop :=
  ∀ p : Sphere, 0 < tau p → θ (tau p) ≠ 0 →
    ∑ j : Fin 3, nablaS (D j) p j =
      -(∑ k : Fin 3, diagonalAd (modelHiggs p.val k)
        (diagonalAd (modelHiggs p.val k) (u.val p))) -
      (lambda * (lambda - 1)) • u.val p

theorem cutEnergy (u : Core) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (ε : ℝ) (hε : 0 < ε) (hzero : ∀ s : ℝ, s ≤ ε → θ s = 0) (lambda : ℝ)
    (heq : ∀ D : Fin 3 → Core, (∀ j p, (D j).val p = nablaS u p j) →
      localEquation u D θ lambda) :
    ∃ eta : Core, (∀ p : Sphere, eta.val p = θ (tau p) • u.val p) ∧
      Integrable (higgsEnergy eta) area ∧
      energy2 eta + (∫ p, higgsEnergy eta p ∂area) =
        lambda * (lambda - 1) * mass2 eta + (∫ p, collarError θ u p ∂area) ∧
      (2 - lambda * (lambda - 1)) * mass2 eta ≤ ∫ p, collarError θ u p ∂area := by
  classical
  obtain ⟨eta, hval, hder⟩ := cut_core u θ hθ ε hε hzero
  obtain ⟨test, htval, htder⟩ := cut_core eta θ hθ ε hε hzero
  choose D hD using Input1NablaCore068.nablaS_core u
  have hloc := heq D hD
  have upper_ae : ∀ᵐ p ∂area, 0 < tau p := ae_restrict_mem upper_open.measurableSet
  let cross := fun p : Sphere => ∑ j : Fin 3, ⟪nablaS u p j, nablaS test p j⟫_ℝ
  let lap := fun p : Sphere => ⟪∑ j : Fin 3, nablaS (D j) p j, test.val p⟫_ℝ
  have cross_int : Integrable cross area := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finset_sum _ (fun j _ => (nablaS_continuous u j).inner (nablaS_continuous test j))
  have lap_int : Integrable lap area := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (continuous_finset_sum _ (fun j _ => nablaS_continuous (D j) j)).inner (core_continuous test)
  have square_id : energy2 eta = (∫ p, cross p ∂area) + ∫ p, collarError θ u p ∂area := by
    rw [← integral_add cross_int (collar_integrable θ hθ u)]
    apply integral_congr_ae
    filter_upwards [upper_ae] with p hp
    unfold cross collarError
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [htder p j hp, hder p j hp, hval p]
    exact cut_pair_square _ _ _ _
  have lap_mass : ∀ᵐ p ∂area, higgsEnergy eta p =
      lap p + lambda * (lambda - 1) * ‖eta.val p‖ ^ 2 := by
    filter_upwards [upper_ae] with p hp
    by_cases hn : θ (tau p) = 0
    · simp [lap, higgsEnergy, htval, hval, hn, Input1Localization043.ad_smul,
        show ∀ a : Space, diagonalAd a (0 : V) = 0 by
          intro a
          simpa only [zero_smul] using (Input1Localization043.ad_smul a 0 (0 : V))]
    · unfold lap
      rw [hloc p hp hn, htval p, hval p]
      rw [inner_sub_left, inner_neg_left, sum_inner]
      simp only [point_skew, Finset.sum_neg_distrib, neg_neg]
      simp only [higgsEnergy, hval, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  have mi := (mass2_integrable eta).const_mul (lambda * (lambda - 1))
  have pot_int : Integrable (higgsEnergy eta) area := (lap_int.add mi).congr
    (lap_mass.mono (fun _ h => h.symm))
  have pot : (∫ p, higgsEnergy eta p ∂area) = (∫ p, lap p ∂area) +
      lambda * (lambda - 1) * mass2 eta := by
    rw [integral_congr_ae lap_mass, integral_add lap_int mi, integral_const_mul]
    rfl
  have green : (∫ p, cross p ∂area) = -(∫ p, lap p ∂area) := core_green u test D hD
  have identity : energy2 eta + (∫ p, higgsEnergy eta p ∂area) =
      lambda * (lambda - 1) * mass2 eta + (∫ p, collarError θ u p ∂area) := by
    linarith
  have pos : 0 ≤ ∫ p, higgsEnergy eta p ∂area :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨eta, hval, pot_int, identity, ?_⟩
  nlinarith [(Input1AngularBounds034.angular_bounds eta).1]

end Input1StepAEnergy
#print axioms Input1StepAEnergy.cutEnergy
