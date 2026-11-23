import NewtonHolderEstimate
import ScalarHessianRepresentation
import AnnularTranslationConvolution
import ScalarHessianPairInterface

/-! The actual two-point scalar Hessian estimate. The centered singular
source, the fixed signed mean and the smooth annular error are all proved
from the Newton kernel. No Schauder estimate or gradient bound is supplied. -/
noncomputable section
set_option autoImplicit false
namespace KWActualScalarPairBound
open KWA3ScalarRescaleDefs KWScalarHessianConsumer KWScalarSchauderAssembly
open KWNewtonKernel (newton newtonMass newton_mass_positive)
open KWNewtonHolderPair MeasureTheory Set Metric
open scoped ContDiff

theorem translated_support_in_scalar_ball (chi : Spatial→ℝ)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (x : Spatial) (hx : x∈ball (0:Spatial) (1/16)) :
    ∀u∈tsupport chi,x+u∈ball (0:Spatial) (1/4) := by
  intro u hu
  have hx' : ‖x‖<(1/16:ℝ) := by simpa only [mem_ball,dist_zero_right] using hx
  have hu' : ‖u‖<(3/16:ℝ) := by simpa only [mem_ball,dist_zero_right] using hs hu
  simp only [mem_ball,dist_zero_right]
  exact (norm_add_le x u).trans_lt (by linarith)

/-- A universal constant for the actual local Hessian difference. Compact
support is only an intermediate normalization, later derived from the
original scalar data. All analytic estimates here are proved. -/
theorem actual_local_scalar_pair_bound : LocalScalarPairBound := by
  obtain ⟨chi,psi,hc,hcc,hcs,hco,_hp,_hpc,_hps,_hpo⟩ := exists_scalar_cutoffs
  obtain ⟨CS,hCS,hSource⟩ := KWNewtonHolderEstimate.actual_singular_source_holder chi hc hcc hcs hco
  obtain ⟨CE,hCE,hError⟩ := KWAnnularTranslation.actual_error_translated_pairing_uniform
    chi hc hcc hco (closedBall (0:Spatial) 2) (isCompact_closedBall _ _)
  let J : Fin 3→Fin 3→ℝ := fun i j=>∫u,newton 0 u*hessian chi u i j
  let C : ℝ := (CS+‖J‖+CE)/newtonMass
  have hC : 0≤C := div_nonneg (by positivity) newton_mass_positive.le
  refine ⟨C,hC,?_⟩
  intro f hf hfs g hg A F hA hF hValue hHolder hPDE x hx y hy hsmall
  by_cases heq : x=y
  · subst y
    simp
  have hxy : 0<dist x y := dist_pos.mpr heq
  have hone : dist x y≤1 := hsmall.trans (by norm_num)
  have hpow : dist x y≤(dist x y)^(1/3:ℝ) :=
    Real.self_le_rpow_of_le_one hxy.le hone (by norm_num)
  let T : Spatial→Fin 3→Fin 3→ℝ := fun p i j=>∫z,sourcePair 0 chi g p i j z
  let E : Spatial→Fin 3→Fin 3→ℝ := fun p i j=>
    ∫u,f (p+u)*cutoffError chi (fun v=>hessian (newton 0) v i j) u
  have hRep (p : Spatial) (hp : p∈ball (0:Spatial) (1/16)) (i j : Fin 3) :
      -(newtonMass*hessian f p i j)=T p j i+g p*J i j-E p j i := by
    dsimp [T,J,E]
    rw [source_pair_recenter]
    exact KWScalarHessianRepresentation.actual_singular_hessian_representation
      chi f g hc hcc hco (3/16) (by norm_num) hcs hf hg F hF hHolder p
      (fun u hu=>hPDE (p+u) (translated_support_in_scalar_ball chi hcs p hp u hu)) j i
  have hBound (i j : Fin 3) :
      |hessian f x i j-hessian f y i j|≤C*(A+F)*(dist x y)^(1/3:ℝ) := by
    have hs : |T x j i-T y j i|≤CS*F*(dist x y)^(1/3:ℝ) :=
      hSource g hg F hF hHolder x y hxy hsmall j i
    have he : |E x j i-E y j i|≤CE*A*(dist x y)^(1/3:ℝ) :=
      (hError f hf.continuous hfs A hA hValue x y j i).trans
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCE hA))
    have hj : |J i j|≤‖J‖ :=
      (norm_le_pi_norm (J i) j).trans (norm_le_pi_norm J i)
    have hm : |(g x-g y)*J i j|≤‖J‖*F*(dist x y)^(1/3:ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul (hHolder x y) hj (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hdiff : -(newtonMass*(hessian f x i j-hessian f y i j))=
        (T x j i-T y j i)+(g x-g y)*J i j-(E x j i-E y j i) := by
      have hxrep := hRep x hx i j
      have hyrep := hRep y hy i j
      linarith
    have hnum : newtonMass*|hessian f x i j-hessian f y i j|≤
        (CS+‖J‖+CE)*(A+F)*(dist x y)^(1/3:ℝ) := by
      calc
        _ = |-(newtonMass*(hessian f x i j-hessian f y i j))| := by
          rw [abs_neg,abs_mul,abs_of_pos newton_mass_positive]
        _ = |(T x j i-T y j i)+(g x-g y)*J i j-(E x j i-E y j i)| := by rw [hdiff]
        _ ≤ (|T x j i-T y j i|+|(g x-g y)*J i j|)+|E x j i-E y j i| :=
          (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
        _ ≤ (CS*F*(dist x y)^(1/3:ℝ)+‖J‖*F*(dist x y)^(1/3:ℝ))+
            CE*A*(dist x y)^(1/3:ℝ) := add_le_add (add_le_add hs hm) he
        _ = ((CS+‖J‖)*F+CE*A)*(dist x y)^(1/3:ℝ) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg hCS hA,mul_nonneg (norm_nonneg J) hA,mul_nonneg hCE hF]
    calc
      _ ≤ ((CS+‖J‖+CE)*(A+F)*(dist x y)^(1/3:ℝ))/newtonMass :=
        (le_div_iff₀ newton_mass_positive).mpr (by simpa only [mul_comm] using hnum)
      _ = C*(A+F)*(dist x y)^(1/3:ℝ) := by dsimp [C];ring
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤C*(A+F)*(dist x y)^(1/3:ℝ))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤C*(A+F)*(dist x y)^(1/3:ℝ))).mpr
  intro j
  exact hBound i j

end KWActualScalarPairBound
