import NewtonNearCutoffIntegral
import NewtonCutoffDifference
import TruncatedNewtonCancellation

/-! Literal near/far algebra for the centered source integral. The signed
constant-source term is retained; its omission would lose the cancellation. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonHolderEstimate
open KWA3ScalarRescaleDefs KWNewtonHolderPair KWNewtonNearCutoff
open KWNewtonCutoffDifference KWTruncatedNewton MeasureTheory Set Metric Filter
open KWNewtonKernel (newton)

def farSourcePair (epsilon : ℝ) (chi g : Spatial→ℝ) (x y : Spatial)
    (i j : Fin 3) (z : Spatial) : ℝ :=
  (1-nearCutoff chi x y z)*
    (cutoffKernel epsilon chi i j (z-x)-cutoffKernel epsilon chi i j (z-y))*(g z-g x)

theorem source_pair_difference_split (epsilon : ℝ) (chi g : Spatial→ℝ)
    (x y : Spatial) (i j : Fin 3) (z : Spatial) :
    sourcePair epsilon chi g x i j z-sourcePair epsilon chi g y i j z=
      nearCutoff chi x y z*(sourcePair epsilon chi g x i j z-sourcePair epsilon chi g y i j z)+
      farSourcePair epsilon chi g x y i j z+
      (g y-g x)*truncatedKernel epsilon chi chi (64*dist x y) i j (z-y) := by
  unfold sourcePair farSourcePair cutoffKernel truncatedKernel nearCutoff
  ring

theorem source_pair_integral_split (epsilon : ℝ) (he : epsilon≠0)
    (chi g : Spatial→ℝ) (hc : Continuous chi) (hcc : HasCompactSupport chi)
    (hg : Continuous g) (D : ℝ) (hcb : ∀z,|chi z|≤D)
    (x y : Spatial) (i j : Fin 3)
    (hfar : Integrable (farSourcePair epsilon chi g x y i j))
    (htrunc : Integrable (truncatedKernel epsilon chi chi (64*dist x y) i j)) :
    (∫z,sourcePair epsilon chi g x i j z)-(∫z,sourcePair epsilon chi g y i j z)=
      (∫z,nearCutoff chi x y z*(sourcePair epsilon chi g x i j z-sourcePair epsilon chi g y i j z))+
      (∫z,farSourcePair epsilon chi g x y i j z)+
      (g y-g x)*(∫u,truncatedKernel epsilon chi chi (64*dist x y) i j u) := by
  have hsx := source_pair_integrable epsilon he chi g hc hcc hg x i j
  have hsy := source_pair_integrable epsilon he chi g hc hcc hg y i j
  have hn := (hsx.sub hsy).bdd_mul' (near_cutoff_continuous chi hc x y).aestronglyMeasurable
    (Eventually.of_forall (fun z=>show ‖nearCutoff chi x y z‖≤D from near_cutoff_bound chi D hcb x y z))
  have ht := (htrunc.comp_sub_right y).const_mul (g y-g x)
  simp only [Pi.sub_apply] at hn
  rw [←integral_sub hsx hsy]
  have heq : (fun z=>sourcePair epsilon chi g x i j z-sourcePair epsilon chi g y i j z)=
      fun z=>nearCutoff chi x y z*(sourcePair epsilon chi g x i j z-sourcePair epsilon chi g y i j z)+
      farSourcePair epsilon chi g x y i j z+
      (g y-g x)*truncatedKernel epsilon chi chi (64*dist x y) i j (z-y) := by
    funext z
    exact source_pair_difference_split epsilon chi g x y i j z
  rw [heq]
  have hadd := integral_add (hn.add hfar) ht
  simp only [Pi.add_apply] at hadd
  rw [hadd,integral_add hn hfar,integral_const_mul,integral_sub_right_eq_self]

end KWNewtonHolderEstimate
