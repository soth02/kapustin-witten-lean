import A3ActualBackgroundHolderCoefficients
import A3ActualBackgroundHolderAlgebra
import A4NahmPhysicalConnection
noncomputable section
namespace KWA3ActualBackgroundHolderChart
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWA3HolderSpace KWA3HolderWeight KWA3InitialHolderData
open KWA3ActualSourceHolderPolynomial KWA3ActualBackgroundHolderAlgebra
open KWA3ActualBackgroundHolderGeometry KWA3ActualBackgroundHolderRatio
open KWA3ActualBackgroundHolderCoefficients KWActualRemainderJets KWTargetScalarResidualInput
open KWOrdinaryCollarDecomposition KWA4NahmPhysicalConnection KWA4NahmTau
open Set
open scoped ContDiff

private def connectionLinear : (Fin 3→ℝ) →L[ℝ] Fields :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g=>![0,g 1 • T,(-g 0) • T,0]
      map_add' := by intro v w; ext i; fin_cases i <;> simp [add_smul,neg_add,add_comm]
      map_smul' := by intro c v; ext i; fin_cases i <;> simp [smul_smul,mul_comm,mul_assoc,mul_left_comm] }

def chartReference (d : Data) (s : Amplitude) : Correction :=
  (chartConnection d s,fun p=>(p 3)⁻¹ • chartTau d s p)

theorem chart_difference_formula (d : Data) (s : Amplitude) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) :
    correctionValue (collar d s-chartReference d s) p=
      (connectionLinear (gradientError d p)+
        (boundaryModulus d (boundaryPoint p)/distanceProduct d p-1) • spinCoefficient d s p,
       gradientError d p 2 • normalCoefficient d s p+
        ((Real.exp (-scalarRemainder d p)-1)/p 3) • exponentialCoefficient d s p) := by
  have he : extendPoint (boundaryPoint p) (p 3)=p := by ext i; fin_cases i <;> rfl
  have ha := connection_decomposition d s (boundaryPoint p) (p 3) hp ho
  have hb := higgs_decomposition d s (boundaryPoint p) (p 3) hp ho
  rw [he] at ha hb
  rw [←scalar_remainder_eq d p hp ho] at hb
  apply Prod.ext
  · change (collar d s).1 p-(chartReference d s).1 p=_
    rw [ha]
    have hc : scalarConnectionError d (boundaryPoint p) (p 3)=connectionLinear (gradientError d p) := by
      simp only [scalarConnectionError,he]
      rfl
    rw [hc]
    change leadingConnection d s (boundaryPoint p)+_+_ - leadingConnection d s (boundaryPoint p)=_
    dsimp only [spinCoefficient]
    abel
  · change (collar d s).2 p-(chartReference d s).2 p=_
    rw [hb]
    ext i k
    simp [chartReference,chartTau,normalCoefficient,exponentialCoefficient,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem chart_difference_holder (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (ho : K⊆ordinaryBoundary d) (eta beta : ℝ) (he : eta≤1) (hb : beta<2)
    (hgrad : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ) (gradientError d))
    (hexp : WeightedHolderOn (heightWindow K eta) beta (1/3:ℝ)
      (fun p=>Real.exp (-scalarRemainder d p)-1)) :
    WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ)
      (correctionValue (collar d s-chartReference d s)) := by
  let Ω := heightWindow K eta
  have hΩ := heightWindow_height K eta he
  have hcoef (f : Point→Fields) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f (ordinaryCylinder d)) :
      WeightedHolderOn Ω 0 (1/3:ℝ) f :=
    compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K) Ω f
      (ordinaryCylinder_open d) (closedHeightWindow_compact K hK) (fun _ hp=>ho hp.1)
      (hf.of_le (by simp)) (heightWindow_subset_closed K eta he) hΩ _ (by norm_num) (by norm_num)
  have hs := coefficient_smooth d hd s hg
  have hn := hcoef _ hs.1
  have hx := hcoef _ hs.2.1
  have hsp := hcoef _ hs.2.2
  have hr : WeightedHolderOn Ω 0 (1/3:ℝ) (ratioCoefficient d) :=
    compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K) Ω _
      (ordinaryCylinder_open d) (closedHeightWindow_compact K hK) (fun _ hp=>ho hp.1)
      ((ratio_coefficient_smooth d).of_le (by simp))
      (heightWindow_subset_closed K eta he) hΩ _ (by norm_num) (by norm_num)
  have hr2 := weightedHolder_height_shift hΩ 2 hr
  have hratio : WeightedHolderOn Ω (beta-1) (1/3:ℝ)
      (fun p=>boundaryModulus d (boundaryPoint p)/distanceProduct d p-1) := by
    apply weightedHolder_lower_weight hΩ (show beta-1≤(0:ℝ)+2 by linarith)
      (by norm_num) (by norm_num)
    apply weightedHolder_congr ?_ hr2
    intro p hp
    simp only [smul_eq_mul,Real.rpow_two]
    exact (ratio_factorization d p (ho hp.1)).symm
  have hexp' : WeightedHolderOn Ω (beta-1) (1/3:ℝ)
      (fun p=>(Real.exp (-scalarRemainder d p)-1)/p 3) := by
    have hh := weightedHolder_height_shift hΩ (-1) hexp
    simpa [sub_eq_add_neg,Real.rpow_neg_one,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh
  have hA := weightedHolder_add (weightedHolder_linear connectionLinear hgrad)
    (by simpa only [add_zero] using weightedHolder_smul hΩ hratio hsp)
  have hPhi := weightedHolder_add
    (by simpa only [add_zero] using (weightedHolder_smul hΩ
      (weightedHolder_linear (ContinuousLinearMap.proj (2:Fin 3)) hgrad) hn))
    (by simpa only [add_zero] using weightedHolder_smul hΩ hexp' hx)
  apply weightedHolder_congr ?_ (weightedHolder_prod hA hPhi)
  intro p hp
  exact (chart_difference_formula d s p hp.2.1 (ho hp.1)).symm

end KWA3ActualBackgroundHolderChart
