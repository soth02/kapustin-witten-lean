import WeightedCoreRadialBound
import FermiNorthGlobalBound
import CorePowerIntegrability

set_option autoImplicit false
noncomputable section
namespace KWTargetFermiCoreProfileIntegral
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWTargetSource
open KWTargetScalarImport KWTargetScalarResidualInput KWTargetOrdinaryBound
open KWTargetFermiCoreGeometry KWTargetFermiCoreRadius KWTargetFermiResidualProfile
open KWTargetWeightedCoreRadialBound KWTargetFermiCoreEstimate
open MeasureTheory Set Filter
open scoped ENNReal

/-- Thin and north regions cover the entire actual core, with one constant
on each fixed bounded time and spatial window. The supplied scalar inputs
are explicit; no profile estimate is assumed. -/
theorem bounded_core_weighted_profile (d : Data) (hd : ValidData d) (hI0 : I0 d)
    (epsilon beta : ℝ) (he : 0≤epsilon) (he1 : epsilon<1/2)
    (hb : 1+epsilon≤beta) (hThin : ThinScalarJets d beta)
    (j : Fin 2) (T L : ℝ) (hT : 0≤T) (hL : 0<L) :
    ∃K:ℝ, 0≤K ∧ ∀p:Point, p∈halfSpace → boundaryPoint p∈core d j →
      p 3≤d.Y → |p 0|≤T → distance d j p≤L →
      ∀row:Fin 7, ∀a:Fin 3,
      |(weight epsilon (p 3))⁻¹*profile d p row a|≤K*(distance d j p)^(-1-epsilon) := by
  have hY : 0<d.Y := hd.2.2.2.2.1
  obtain ⟨c,hc,hc1,Kt,hKt,hthin⟩ :=
    thin_core_weighted_radial d hd epsilon beta d.Y he (by linarith) hb hY.le hThin
  let A : ℝ := 1+1/c
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨Cn,hCn,hnorth⟩ := KWTargetFermiNorthGlobalBound.north_bounded_profile
    d hd.1 hI0 j (-T) T (by linarith) A hA L hL
  let Kn : ℝ := Cn*(1+d.Y)^epsilon*A^epsilon
  have hKn : 0≤Kn := by dsimp [Kn]; positivity
  refine ⟨Kt+Kn,add_nonneg hKt hKn,?_⟩
  intro p hp hcore hy ht hR row a
  have hRp : 0<distance d j p := Real.sqrt_pos.mpr (by have hyp : 0<p 3 := hp; positivity)
  have hpow : 0≤(distance d j p)^(-1-epsilon) := Real.rpow_nonneg hRp.le _
  by_cases hside : p 3<c*rootDistance d (boundaryPoint p)
  · exact (hthin j p hp hy hcore hside row a).trans (by nlinarith)
  · have hn : distance d j p≤A*p 3 :=
      north_radius_bound d hd j p hp hcore c hc (le_of_not_gt hside)
    have ht' : p 0∈Icc (-T) T := abs_le.mp ht
    have hf := hnorth p hp ht' hR hn row a
    have hw := north_weighted_bound epsilon (p 3) (distance d j p) d.Y A Cn
      (profile d p row a) he hp hRp hA hCn hy hn hf
    change _ ≤ Kn*(distance d j p)^(-1-epsilon) at hw
    exact hw.trans (by nlinarith)

/-- Actual density, in all 21 components, dominated by the integrable radial
power. This is a consequence of scalar data and geometry, not a hypothesis. -/
theorem bounded_core_density (d : Data) (hd : ValidData d) (hI0 : I0 d)
    (epsilon beta : ℝ) (he : 0≤epsilon) (he1 : epsilon<1/2)
    (hb : 1+epsilon≤beta) (hThin : ThinScalarJets d beta)
    (j : Fin 2) (T L : ℝ) (hT : 0≤T) (hL : 0<L) :
    ∃K:ℝ, 0≤K ∧ ∀p:Point, p∈halfSpace → boundaryPoint p∈core d j →
      p 3≤d.Y → |p 0|≤T → distance d j p≤L →
      profileDensity d epsilon p≤K*(distance d j p)^(-2-2*epsilon) := by
  obtain ⟨K,hK,hbound⟩ := bounded_core_weighted_profile d hd hI0 epsilon beta he he1 hb hThin j T L hT hL
  refine ⟨21*K^2,by positivity,?_⟩
  intro p hp hc hy ht hr
  have hR : 0≤distance d j p := Real.sqrt_nonneg _
  have hsq : ((distance d j p)^(-1-epsilon))^2=(distance d j p)^(-2-2*epsilon) := by
    rw [←Real.rpow_natCast ((distance d j p)^(-1-epsilon)) 2,←Real.rpow_mul hR]
    congr 1
    norm_num
    ring
  have hterm (row : Fin 7) (a : Fin 3) :
      ((weight epsilon (p 3))⁻¹*profile d p row a)^2≤K^2*(distance d j p)^(-2-2*epsilon) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hbound p hp hc hy ht hr row a) 2
    simpa only [sq_abs,mul_pow,hsq] using hh
  unfold profileDensity sourceDensity weightedSource
  calc
    _ ≤ ∑row:Fin 7, ∑a:Fin 3, K^2*(distance d j p)^(-2-2*epsilon) :=
      Finset.sum_le_sum (fun row _ => Finset.sum_le_sum (fun a _ => hterm row a))
    _ = _ := by simp; ring

/-- The actual fixed scalar profile has finite weighted squared integral on
each bounded core window. No source/profile finiteness premise is consumed. -/
theorem profile_integral_finite (d : Data) (hd : ValidData d) (hI0 : I0 d)
    (epsilon beta : ℝ) (he : 0≤epsilon) (he1 : epsilon<1/2)
    (hb : 1+epsilon≤beta) (hThin : ThinScalarJets d beta)
    (j : Fin 2) (T L : ℝ) (hT : 0≤T) (hL : 0<L)
    (S : Set Point) (hS : MeasurableSet S)
    (hgeo : ∀p∈S, p∈halfSpace ∧ boundaryPoint p∈core d j ∧
      p 3≤d.Y ∧ |p 0|≤T ∧ distance d j p≤L) :
    (∫⁻p in S, ENNReal.ofReal (profileDensity d epsilon p) ∂halfSpaceMeasure)<⊤ := by
  obtain ⟨K,hK,hbound⟩ := bounded_core_density d hd hI0 epsilon beta he he1 hb hThin j T L hT hL
  have hfinite := KWTargetCorePower.lintegral_bounded_core d j epsilon T L he he1 hL.le S
    (fun p hp => ⟨(hgeo p hp).2.2.2.1,(hgeo p hp).2.2.2.2⟩)
  have hle : (∫⁻p in S, ENNReal.ofReal (profileDensity d epsilon p) ∂halfSpaceMeasure)≤
      ENNReal.ofReal K*∫⁻p in S, ENNReal.ofReal ((distance d j p)^(-2-2*epsilon)) ∂halfSpaceMeasure := by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with p hp
    rw [←ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hh,hc,hy,ht,hr⟩ := hgeo p hp
    exact hbound p hh hc hy ht hr
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)

end KWTargetFermiCoreProfileIntegral
