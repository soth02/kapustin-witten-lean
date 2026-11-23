import A3TransportedOrdinaryAlgebra

noncomputable section
set_option maxHeartbeats 0
namespace KWA3TransportedOrdinaryCutoff
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWAlignedAugmentedSource
open KWStaticKWAlgebra KWOperatorConjugation KWQuadraticEnergy KWA1Operator
open KWA1BackgroundInteraction KWA3HolderSpace KWA3OrdinaryParametrix KWA3OrdinaryStep
open KWA3HolderRows KWA3CutoffPhysical KWA3StaticCommutator
open KWStaticKWReconstruction Set Filter
open scoped Topology

theorem physical_zero_of_eventually_zero (R w : Correction) (p : Point)
    (hz : correctionValue w =ᶠ[𝓝 p] 0) : physicalLinear R w p=0 := by
  have hv := hz.self_of_nhds
  have hdA : derivatives w.1 p=0 := by
    ext axis i k
    have he : (fun t => w.1 (Function.update p axis t) i k) =ᶠ[𝓝 (p axis)] (fun _ => 0) := by
      have hc : ContinuousAt (fun t : ℝ => Function.update p axis t) (p axis) := by fun_prop
      have hh := hz.comp_tendsto (by simpa using hc.tendsto)
      filter_upwards [hh] with t ht
      exact congrFun (congrFun (congrArg Prod.fst ht) i) k
    simpa [derivatives,KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice] using he.deriv_eq
  have hdP : derivatives w.2 p=0 := by
    ext axis i k
    have he : (fun t => w.2 (Function.update p axis t) i k) =ᶠ[𝓝 (p axis)] (fun _ => 0) := by
      have hc : ContinuousAt (fun t : ℝ => Function.update p axis t) (p axis) := by fun_prop
      have hh := hz.comp_tendsto (by simpa using hc.tendsto)
      filter_upwards [hh] with t ht
      exact congrFun (congrFun (congrArg Prod.snd ht) i) k
    simpa [derivatives,KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice] using he.deriv_eq
  have hA : w.1 p=0 := congrArg Prod.fst hv
  have hP : w.2 p=0 := congrArg Prod.snd hv
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [physicalLinear,hA,hP,hdA,hdP,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bracket]

def sourceCut (chi : Point → ℝ) (e : Output) : Output := fun p => -(chi p • e p)
def differenceCut (chi : Point → ℝ) (W u : Correction) : Output := fun p =>
  chi p • boundedInteraction (correctionValue W p) (correctionValue u p)

/-- A local linear equation gives a full-half-space cutoff identity. Relative
closedness of the containing patch justifies the zero derivative outside it;
global smoothness of the uncut normalized field is not assumed. -/
theorem localized_linear_equation (R u W : Correction) (e : Output)
    (outer region inner : Set Point) (gamma : ℝ)
    (c : OrdinaryCutoff outer inner gamma) (hsub : outer ⊆ region)
    (hopen : IsOpen (halfSpace \ region))
    (hu : ∀p∈region,p∈halfSpace → DifferentiableAt ℝ (correctionValue u) p)
    (he : ∀p∈region,p∈halfSpace → physicalLinear R u p =
      -e p-quadraticOutput u p+boundedInteraction (correctionValue W p) (correctionValue u p)) :
    EqOn (physicalLinear R (scalarMultiply c.chi u))
      (fun p => sourceCut c.chi e p+localizedQuadratic c.chi u p+
        differenceCut c.chi W u p+localizedCommutator c.chi u p) halfSpace := by
  intro p hp
  by_cases hr : p∈region
  · have hc := (((c.smooth p hp).differentiableWithinAt (by simp)).differentiableAt
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hp))
    rw [physical_product_rule R u c.chi p hc (hu p hr hp),he p hr hp]
    simp only [sourceCut,localizedQuadratic,differenceCut,localizedCommutator,
      smul_add,smul_sub,smul_neg,sub_eq_add_neg]
  · have ho : p∉outer := fun h => hr (hsub h)
    have hz : correctionValue (scalarMultiply c.chi u) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hp,hr⟩] with q hq
      have hchi := c.supported q hq.1 (fun h => hq.2 (hsub h))
      simp [scalarMultiply,correctionValue,hchi]
    rw [physical_zero_of_eventually_zero R _ p hz]
    simp [sourceCut,localizedQuadratic,differenceCut,localizedCommutator,
      c.supported p hp ho,c.gradient_supported p hp ho,commutator,bracket,
      KWPrincipalSymbol.orderedRows,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,
      Matrix.vecHead,Matrix.vecTail]
    ext r k
    fin_cases r <;> fin_cases k <;> rfl

end KWA3TransportedOrdinaryCutoff
