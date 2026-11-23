import Input3AllPeriodSeparation
import Input3FourierSeparation
import Input3TangentWeight
import Graph545

open Set KWTargetPerturbation KWMW268 KWGraph545 KWFmu370
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3SourceModes (coord)
open Input3OriginalProjectors (slice_cont band)
open CubeOrthogonality1160 (Q phase)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

def chartCoefficient (k : ℕ) (u : Point → St) (s : ℝ) (l : Fin 24) (n : Label) : ℂ :=
  coefficient (a k) (fun x => coord l (u (pt x s))) n

theorem chart_coefficient_congr {k : ℕ} {u v : Point → St} (h : EqOn u v (Q0box k))
    {s : ℝ} (hs : s ∈ band) (l : Fin 24) (n : Label) :
    chartCoefficient k u s l n = chartCoefficient k v s l n := by
  unfold chartCoefficient coefficient
  congr 1
  apply MeasureTheory.setIntegral_congr_fun (CubeOrthogonality1160.measurableSet_Q _)
  intro x hx
  have hh : pt x s ∈ Q0box k := ⟨by simpa only [pt,Fin.snoc_castSucc] using hx,
    by simpa only [pt_height] using hs⟩
  change phase _ n x * coord l (u (pt x s)) = phase _ n x * coord l (v (pt x s))
  rw [h hh]

theorem periodic_slice {k : ℕ} {U : Point → St} (hU : PeriodicInterior k U)
    {s : ℝ} (hs : s ∈ band) (l : Fin 24) (x : Space) (j : Fin 3) :
    coord l (U (pt (x+Pi.single j (2*a k)) s)) = coord l (U (pt x s)) := by
  have hs1 {ι : Type} [DecidableEq ι] (i : ι) (t : ℝ) :
      t • (Pi.single i (1:ℝ) : ι → ℝ) = Pi.single i t := by
    ext j
    by_cases h : i=j <;> simp [Pi.single_apply,h]
  rw [← hs1 j (2*a k),Input3ModeCommutation.pt_add_tangent,hs1]
  exact congrArg (coord l) (hU (pt x s) ((pt_slab ..).2 hs) j)

/-- The full collection of height-slice coefficients determines all values of
the periodic representative on the open slab, including its tangential seams. -/
theorem representative_eq {k : ℕ} {U V : Point → St}
    (hU : ContinuousOn U KWMW272.Slab) (hV : ContinuousOn V KWMW272.Slab)
    (hu : PeriodicInterior k U) (hv : PeriodicInterior k V)
    (he : ∀ s ∈ band, ∀ l n, chartCoefficient k U s l n = chartCoefficient k V s l n) :
    EqOn U V KWMW272.Slab := by
  intro p hp
  let x : Space := fun j => p j.castSucc
  have ep : pt x (p 3) = p := by
    funext i
    refine Fin.lastCases (pt_height ..) (fun j => ?_) i
    exact Fin.snoc_castSucc ..
  rw [← ep]
  apply KWXprimeU0.flat.injective
  funext l
  apply Complex.ofReal_injective
  have H := coefficients_determine (a_pos k) ((coord l).continuous.comp (slice_cont U hU hp))
    ((coord l).continuous.comp (slice_cont V hV hp)) (periodic_slice hu hp l)
    (periodic_slice hv hp l) (he _ hp l)
  exact congrFun H x

theorem hmu_eq_of_chart {k : ℕ} {μ : ℝ} {q r : KWHmu396.HmuQ k μ}
    (h : EqOn (KWHmu396.Tq k μ q) (KWHmu396.Tq k μ r) (Q0box k)) : q=r := by
  apply sub_eq_zero.mp
  obtain ⟨v,hv⟩ := KWHmu396.mkH_surj (q-r)
  rw [← hv,KWHmu396.mkH_eq_zero]
  funext p
  by_cases hp : p ∈ Q0box k
  · rw [← KWHmu396.Tq_mk,hv,map_sub,Pi.sub_apply,h hp,sub_self,Pi.zero_apply]
  · exact TV_off k v.val hp

theorem fmu_eq_of_chart {k : ℕ} {μ : ℝ} {q r : Fraw540 k μ}
    (h : EqOn (KWFmu387.TVq k St (1/3) μ q) (KWFmu387.TVq k St (1/3) μ r) (Q0box k)) : q=r := by
  apply sub_eq_zero.mp
  obtain ⟨v,hv⟩ := KWFmu387.mkQ'_surj (q-r)
  rw [← hv,KWFmu387.mkQ'_eq_zero]
  funext p
  by_cases hp : p ∈ Q0box k
  · rw [← KWFmu387.TVq_mk,hv,map_sub,Pi.sub_apply,h hp,sub_self,Pi.zero_apply]
  · exact TV_off k v.val hp

/-- Original all-period source classes are separated by the true cell coefficients
of the masked descended chart, for all weights of the original 545 carrier. -/
theorem forcing_separation {k : ℕ} {μ : ℝ} (q r : Fper540 k μ)
    (he : ∀ s ∈ band, ∀ l n, chartCoefficient k (KWFmu387.TVq k St (1/3) μ q) s l n =
      chartCoefficient k (KWFmu387.TVq k St (1/3) μ r) s l n) : q=r := by
  obtain ⟨U,hU,hu,eU⟩ := q.property
  obtain ⟨V,hV,hv,eV⟩ := r.property
  have H := representative_eq hU hV hu hv (fun s hs l n =>
    (chart_coefficient_congr eU hs l n).trans ((he s hs l n).trans (chart_coefficient_congr eV hs l n).symm))
  apply Subtype.ext
  apply fmu_eq_of_chart
  intro p hp
  exact (eU hp).symm.trans ((H hp.2).trans (eV hp))

/-- Homogeneous reconstruction on the actual H quotient: any two corrected states
with continuous periodic representatives are equal if all original cell coefficients agree. -/
theorem state_separation {k : ℕ} {μ : ℝ} {q r : KWHmu396.HmuQ k μ} {U V : Point → St}
    (hU : ContinuousOn U KWMW272.Slab) (hV : ContinuousOn V KWMW272.Slab)
    (hu : PeriodicInterior k U) (hv : PeriodicInterior k V)
    (eU : EqOn U (KWHmu396.Tq k μ q) (Q0box k)) (eV : EqOn V (KWHmu396.Tq k μ r) (Q0box k))
    (he : ∀ s ∈ band, ∀ l n, chartCoefficient k (KWHmu396.Tq k μ q) s l n =
      chartCoefficient k (KWHmu396.Tq k μ r) s l n) : q=r := by
  have H := representative_eq hU hV hu hv (fun s hs l n =>
    (chart_coefficient_congr eU hs l n).trans ((he s hs l n).trans (chart_coefficient_congr eV hs l n).symm))
  apply hmu_eq_of_chart
  intro p hp
  exact (eU hp).symm.trans ((H hp.2).trans (eV hp))

end Input3AllPeriodSeparation
