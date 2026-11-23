import A3OutputL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
namespace KWA3LocalOutput
open KWTargetPerturbation KWTargetEnergy MeasureTheory Filter
open scoped Topology ENNReal

/-- Multiplication by pointwise finite linear coefficients has a closed L2
fiber graph. No uniform coefficient bound or coefficient regularity is
needed for this implication; both convergent sequences are actual L2 elements. -/
theorem fiber_graph_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Point→E→L[ℝ]F) (X : ℕ→Lp E 2 halfSpaceMeasure) (Y : ℕ→Lp F 2 halfSpaceMeasure)
    (x : Lp E 2 halfSpaceMeasure) (y : Lp F 2 halfSpaceMeasure)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hgraph : ∀n, (fun p=>Y n p)=ᵐ[halfSpaceMeasure] (fun p=>A p (X n p))) :
    (fun p=>y p)=ᵐ[halfSpaceMeasure] (fun p=>A p (x p)) := by
  obtain ⟨a,ha,hxa⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  obtain ⟨b,hb,hyb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hY.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂halfSpaceMeasure, ∀n, Y n p=A p (X n p) := ae_all_iff.mpr hgraph
  filter_upwards [hxa,hyb,hall] with p hx hy hg
  have hx' := (A p).continuous.continuousAt.tendsto.comp (hx.comp hb.tendsto_atTop)
  have he : (fun n=>A p (X (a (b n)) p))=(fun n=>Y (a (b n)) p) :=
    funext (fun n=>(hg (a (b n))).symm)
  change Tendsto (fun n=>A p (X (a (b n)) p)) atTop (𝓝 (A p (x p))) at hx'
  rw [he] at hx'
  exact tendsto_nhds_unique hy hx'

/-- In particular there is no nonzero output above a zero input in the
closed fiber graph; this is the closability implication. -/
theorem fiber_graph_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Point→E→L[ℝ]F) (X : ℕ→Lp E 2 halfSpaceMeasure) (Y : ℕ→Lp F 2 halfSpaceMeasure)
    (y : Lp F 2 halfSpaceMeasure)
    (hX : Tendsto X atTop (𝓝 0)) (hY : Tendsto Y atTop (𝓝 y))
    (hgraph : ∀n, (fun p=>Y n p)=ᵐ[halfSpaceMeasure] (fun p=>A p (X n p))) : y=0 := by
  apply Lp.ext
  have h := fiber_graph_limit A X Y 0 y hX hY hgraph
  filter_upwards [h,Lp.coeFn_zero E (2:ℝ≥0∞) halfSpaceMeasure,
    Lp.coeFn_zero F (2:ℝ≥0∞) halfSpaceMeasure] with p hp he hf
  rw [hp,he,hf]
  simp only [Pi.zero_apply,map_zero]

end KWA3LocalOutput
