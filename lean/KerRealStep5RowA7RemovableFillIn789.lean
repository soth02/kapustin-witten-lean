import KerRealRemovableBounded780
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! A7 continuation: uniqueness and transport for smooth fill-ins.
No existence of a fill-in, and no proof of `KWSequential713.Removable`, is asserted.
The open set below may cross y = 0; the actual target uses only spatialH.
-/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA7RemovableFillIn789
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open Filter Set
open scoped ContDiff Topology

/-- The complement of the two lines is dense in every open set, including at
    both strands and at height zero. No smoothness or equation is used. -/
theorem subset_closure_off (d : Data) (ha : 0 < d.a)
    (U : Set SpatialPoint) (hU : IsOpen U) :
    U ⊆ closure {z | z ∈ U ∧ (polyP d z)^2 + (polyQ z)^2 ≠ 0} := by
  intro z hz
  by_cases hd : (polyP d z)^2 + (polyQ z)^2 ≠ 0
  · exact subset_closure ⟨hz, hd⟩
  have hy : z 1 = 0 := ((KerRealStep5RowA7Removable780.divisor_iff d ha z).mp
    (not_ne_iff.mp hd)).1
  have hcurve : Continuous (fun t : ℝ => Function.update z (1 : Fin 3) t) :=
    continuous_const.update _ continuous_id
  have ht : Tendsto (fun t : ℝ => Function.update z (1 : Fin 3) t)
      (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa only [← hy, Function.update_eq_self] using hcurve.continuousAt.tendsto (x := z 1)
  have htP : Tendsto (fun t : ℝ => Function.update z (1 : Fin 3) t)
      (𝓝[≠] (0 : ℝ)) (𝓝 z) := ht.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htP
  filter_upwards [ht.eventually (hU.mem_nhds hz) |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htU ht0
  refine ⟨htU, ?_⟩
  intro hzero
  have h := ((KerRealStep5RowA7Removable780.divisor_iff d ha
    (Function.update z (1 : Fin 3) t)).mp hzero).1
  exact ht0 (by simpa only [Function.update_same] using h)

/-- Equality on the punctured set determines every continuous fill-in on U. -/
theorem eqOn_of_off {E : Type*} [TopologicalSpace E] [T2Space E]
    (d : Data) (ha : 0 < d.a) (U : Set SpatialPoint) (hU : IsOpen U)
    (f g : SpatialPoint → E) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : ∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 ≠ 0 → f z = g z) :
    EqOn f g U := by
  exact (show EqOn f g {z | z ∈ U ∧ (polyP d z)^2 + (polyQ z)^2 ≠ 0}
    from fun z hz => heq z hz.1 hz.2).of_subset_closure hf hg
      (fun _ hz => hz.1) (subset_closure_off d ha U hU)

/-- This is uniqueness on the overlap, not existence or a gluing choice. -/
theorem fillIn_unique (d : Data) (ha : 0 < d.a)
    (U : Set SpatialPoint) (hU : IsOpen U) (b m n : SpatialPoint → PairValue)
    (hm : ContinuousOn m U) (hn : ContinuousOn n U)
    (hem : ∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 ≠ 0 → m z = muQuotient d b z)
    (hen : ∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 ≠ 0 → n z = muQuotient d b z) :
    EqOn m n U := by
  apply eqOn_of_off d ha U hU m n hm hn
  intro z hz hd
  exact (hem z hz hd).trans (hen z hz hd).symm

/-- Literal coordinate derivatives use one-variable `deriv`, not fderiv by
    definition. This bridge justifies continuity of the actual operator. -/
theorem spatialCoordDeriv_eq_fderiv (f : SpatialPoint → ℝ)
    (z : SpatialPoint) (j : Fin 3) (hf : DifferentiableAt ℝ f z) :
    spatialCoordDeriv f z j = (fderiv ℝ f z) (Pi.single j 1) := by
  have h : HasDerivAt (fun t : ℝ => f (Function.update z j t))
      ((fderiv ℝ f z) (Pi.single j 1)) (z j) := by
    have hh : HasFDerivAt f (fderiv ℝ f z) (Function.update z j (z j)) := by
      simpa only [Function.update_eq_self] using hf.hasFDerivAt
    exact hh.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
  exact h.deriv

theorem coord_deriv_continuous (U : Set SpatialPoint) (hU : IsOpen U)
    (f : SpatialPoint → ℝ) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U) (j : Fin 3) :
    ContinuousOn (fun z => spatialCoordDeriv f z j) U := by
  have hc := (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : SpatialPoint => (Pi.single j 1 : SpatialPoint)) U)
  apply hc.congr
  intro z hz
  exact spatialCoordDeriv_eq_fderiv f z j
    ((hf.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz))

/-- Local equality transfers the actual coordinate derivatives without any
    differentiability assumption. This uses locality of totalized deriv. -/
theorem pairDerivative_congr_nhds (m n : SpatialPoint → PairValue) (z : SpatialPoint)
    (heq : m =ᶠ[𝓝 z] n) (j : Fin 3) : pairDerivative m j z = pairDerivative n j z := by
  apply PiLp.ext
  intro k
  change deriv (fun t => m (Function.update z j t) k) (z j) =
    deriv (fun t => n (Function.update z j t) k) (z j)
  apply Filter.EventuallyEq.deriv_eq
  have hu : Continuous (fun t : ℝ => Function.update z j t) :=
    (continuous_const : Continuous (fun _ : ℝ => z)).update j continuous_id
  have ht : Tendsto (fun t : ℝ => Function.update z j t) (𝓝 (z j)) (𝓝 z) := by
    simpa only [Function.update_eq_self] using hu.continuousAt.tendsto (x := z j)
  filter_upwards [ht.eventually heq] with t ht
  exact congrArg (fun v : PairValue => v k) ht

theorem muRelations_congr_nhds (weight : SpatialPoint → ℝ)
    (c K m n : SpatialPoint → PairValue) (z : SpatialPoint)
    (heq : m =ᶠ[𝓝 z] n) :
    MuRelations weight c K m z ↔ MuRelations weight c K n z := by
  have hd (j : Fin 3) := pairDerivative_congr_nhds m n z heq j
  unfold MuRelations
  rw [hd 0, hd 1, hd 2]

/-- Once a smooth m is constructed, the three original equations extend onto
    the strands by continuity. This lemma supplies no such m. -/
theorem relations_extend (d : Data) (ha : 0 < d.a) (U : Set SpatialPoint) (hU : IsOpen U)
    (weight : SpatialPoint → ℝ) (c K m : SpatialPoint → PairValue)
    (hw : ContinuousOn weight U) (hwne : ∀ z ∈ U, weight z ≠ 0)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c U)
    (hK : ContDiffOn ℝ (∞ : WithTop ℕ∞) K U)
    (hm : ContDiffOn ℝ (∞ : WithTop ℕ∞) m U)
    (hrel : ∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 ≠ 0 → MuRelations weight c K m z) :
    ∀ z ∈ U, MuRelations weight c K m z := by
  have hmi (k : Fin 2) := (contDiffOn_piLp 2).mp hm k
  have hci (k : Fin 2) := ((contDiffOn_piLp 2).mp hc k).continuousOn
  have hKi (k : Fin 2) := ((contDiffOn_piLp 2).mp hK k).continuousOn
  have hd (j : Fin 3) (k : Fin 2) :
      ContinuousOn (fun z => pairDerivative m j z k) U :=
    coord_deriv_continuous U hU (fun z => m z k) (hmi k) j
  have hi : ContinuousOn (fun z => (weight z)⁻¹) U := hw.inv₀ hwne
  have hv (k : Fin 2) : EqOn (fun z => pairDerivative m 2 z k)
      (fun z => (weight z)⁻¹ * K z k) U := by
    apply eqOn_of_off d ha U hU _ _ (hd 2 k) (hi.mul (hKi k))
    intro z hz hzD
    exact congrArg (fun v : PairValue => v k) (hrel z hz hzD).1
  have hcurl : EqOn (fun z => pairDerivative m 1 z 0 - pairDerivative m 0 z 1)
      (fun z => (weight z)⁻¹ * c z 0) U := by
    apply eqOn_of_off d ha U hU _ _ ((hd 1 0).sub (hd 0 1)) (hi.mul (hci 0))
    intro z hz hzD
    exact (hrel z hz hzD).2.1
  have hdiv : EqOn (fun z => pairDerivative m 0 z 0 + pairDerivative m 1 z 1)
      (fun z => (weight z)⁻¹ * c z 1) U := by
    apply eqOn_of_off d ha U hU _ _ ((hd 0 0).add (hd 1 1)) (hi.mul (hci 1))
    intro z hz hzD
    exact (hrel z hz hzD).2.2
  intro z hz
  refine ⟨?_, hcurl hz, hdiv hz⟩
  apply PiLp.ext
  intro k
  exact hv k hz

/-- The equation-transport part of A7 on the actual quotient and any open U.
    The argument m is a supplied intermediate object, not an existence claim
    or an added hypothesis to a purported proof of Removable. -/
theorem fillIn_relations (d : Data) (ha : 0 < d.a) (U : Set SpatialPoint) (hU : IsOpen U)
    (weight : SpatialPoint → ℝ) (b c K m : SpatialPoint → PairValue)
    (hw : ContinuousOn weight U) (hwne : ∀ z ∈ U, weight z ≠ 0)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c U)
    (hK : ContDiffOn ℝ (∞ : WithTop ℕ∞) K U)
    (hm : ContDiffOn ℝ (∞ : WithTop ℕ∞) m U)
    (heq : ∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 ≠ 0 → m z = muQuotient d b z)
    (hrel : ∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 ≠ 0 →
      MuRelations weight c K (muQuotient d b) z) :
    ∀ z ∈ U, MuRelations weight c K m z := by
  apply relations_extend d ha U hU weight c K m hw hwne hc hK hm
  intro z hz hzD
  have hD : Continuous (fun z => (polyP d z)^2 + (polyQ z)^2) :=
    ((KerRealRemovableLocal780.polyP_smooth d).continuous.pow 2).add
      (KerRealRemovableLocal780.polyQ_smooth.continuous.pow 2)
  have hopen : IsOpen {z | z ∈ U ∧ (polyP d z)^2 + (polyQ z)^2 ≠ 0} :=
    hU.inter (isOpen_ne_fun hD continuous_const)
  have hlocal : m =ᶠ[𝓝 z] muQuotient d b := by
    filter_upwards [hopen.mem_nhds ⟨hz, hzD⟩] with q hq
    exact heq q hq.1 hq.2
  exact (muRelations_congr_nhds weight c K m (muQuotient d b) z hlocal).mpr (hrel z hz hzD)

end KerRealStep5RowA7RemovableFillIn789
