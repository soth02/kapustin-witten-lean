import A3CompletedFibers

noncomputable section
namespace KWA3CompletedEquation
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWA3EnergyCarrier KWA3OutputL2 KWA3StaticClosable
open KWA3StaticGraph KWA3NonlinearSetup KWA3GraphContraction KWA3CompletedFibers
open KWA3CompletedDifference KWA2EnergyL4 KWA2QuadraticCoefficients
open MeasureTheory Set Filter

/-- Literal weighted eight-row expression on the existing completed jet
and L4 value representatives. Derivative compatibility is a separate result;
this definition does not identify arbitrary L2 slots with derivatives. -/
def completedExpression (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) (p : Point) : OutputValue :=
  staticFiber d nu p (X.val p) + outputCoefficients d s nu p (X.val p) +
    pack (weightedCoefficient d s nu p (weightedValueMap nu X p)
      (weightedValueMap nu X p)) + pack (residual d nu s 0 p)

/-- The completed contraction equation entails the actual coefficient and
forcing expression almost everywhere, for all eight rows. The only added
input is valid geometry; the maps retain their already stated core meanings. -/
theorem graph_equation_ae {d : Data} {hs : ScalarSmooth d} {s : Amplitude}
    {nu K Cf Ci : ℝ} (P : RealizedData d hs s nu K Cf Ci)
    (hg : ValidGeometry d s) (X : EnergyCarrier nu) (hX : GraphEquation P X) :
    (fun p => completedExpression d s nu X p) =ᵐ[halfSpaceMeasure] 0 := by
  have hstatic := graph_fiber_identity d hs nu X
    ((-P.forcing-P.quadratic X X)-P.perturbation X) hX
  filter_upwards [hstatic,difference_represents d s hg nu P.perturbation
    P.perturbation_core X,quadratic_represents d s hg nu P.quadratic P.quadratic_core X,
    P.forcing_represents,Lp.coeFn_neg P.forcing,
    Lp.coeFn_sub (-P.forcing) (P.quadratic X X),
    Lp.coeFn_sub (-P.forcing-P.quadratic X X) (P.perturbation X)]
    with p hst hd hq hf hn hs' ht
  simp only [Pi.sub_apply,Pi.neg_apply] at hn hs' ht
  rw [ht,hs',hn,hd,hq,hf] at hst
  change completedExpression d s nu X p = 0
  unfold completedExpression
  rw [←hst]
  abel

/-- All eight rows and all three Lie-algebra coordinates vanish on one
common full-measure set, including the affine gauge row. -/
theorem graph_equation_all_rows {d : Data} {hs : ScalarSmooth d} {s : Amplitude}
    {nu K Cf Ci : ℝ} (P : RealizedData d hs s nu K Cf Ci)
    (hg : ValidGeometry d s) (X : EnergyCarrier nu) (hX : GraphEquation P X) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
      completedExpression d s nu X p (r,k) = 0 := by
  filter_upwards [graph_equation_ae P hg X hX] with p hp
  intro r k
  exact congrArg (fun z : OutputValue => z (r,k)) hp

end KWA3CompletedEquation
