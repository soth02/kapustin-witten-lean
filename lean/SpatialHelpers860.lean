import KerRealLocalEncodedExtension857
import KerRealA7RemovableOfLocal827
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
open KWSequential713 KWA3StaticSlices KerRealRemovableCRBridge829
open Filter Set
namespace KerRealLocalSpatialExtension860

noncomputable def phi (r : ℝ) (z : SpatialPoint) : ℂ × ℝ :=
  (((z 0 - r : ℝ) : ℂ) + Complex.I * (z 1 : ℂ), z 2)

theorem embed_phi (r : ℝ) (z : SpatialPoint) : embed r (phi r z).1 (phi r z).2 = z := by
  ext j
  fin_cases j <;> simp [embed, phi]

theorem phi_smooth (r : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (phi r) := by
  have hs (j : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z j) :=
    (ContinuousLinearMap.proj j : SpatialPoint →L[ℝ] ℝ).contDiff
  exact ((Complex.ofRealCLM.contDiff.comp ((hs 0).sub contDiff_const)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hs 1)))).prodMk (hs 2)

theorem decode_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) KerRealRemovableCRBridge829.decode := by
  apply (contDiff_piLp (2 : ENNReal)).mpr
  intro k
  fin_cases k
  · simpa [KerRealRemovableCRBridge829.decode] using Complex.reCLM.contDiff (n := (∞ : WithTop ℕ∞))
  · simpa [KerRealRemovableCRBridge829.decode] using (Complex.imCLM.contDiff (n := (∞ : WithTop ℕ∞))).neg

theorem subset_closure_off_line (r : ℝ) (U : Set SpatialPoint) (hU : IsOpen U) :
    U ⊆ closure {z | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)} := by
  intro z hz
  by_cases hn : ¬ (z 0 = r ∧ z 1 = 0)
  · exact subset_closure ⟨hz, hn⟩
  have hy : z 1 = 0 := (not_not.mp hn).2
  have hcurve : Continuous (fun t : ℝ => Function.update z (1 : Fin 3) t) :=
    continuous_const.update _ continuous_id
  have ht : Tendsto (fun t : ℝ => Function.update z (1 : Fin 3) t)
      (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa only [← hy, Function.update_eq_self] using hcurve.continuousAt.tendsto (x := z 1)
  have htP := ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply mem_closure_of_tendsto htP
  filter_upwards [ht.eventually (hU.mem_nhds hz) |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htU ht0
  exact ⟨htU, fun h => ht0 (by simpa only [Function.update_same] using h.2)⟩

theorem eqOn_of_off_line {E : Type*} [TopologicalSpace E] [T2Space E]
    (r : ℝ) (U : Set SpatialPoint) (hU : IsOpen U) (f g : SpatialPoint → E)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → f z = g z) : EqOn f g U := by
  exact (show EqOn f g {z | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)}
    from fun z hz => heq z hz.1 hz.2).of_subset_closure hf hg
      (fun _ hz => hz.1) (subset_closure_off_line r U hU)

theorem relations_extend_line (r : ℝ) (U : Set SpatialPoint) (hU : IsOpen U)
    (weight : SpatialPoint → ℝ) (c K m : SpatialPoint → PairValue)
    (hw : ContinuousOn weight U) (hwne : ∀ z ∈ U, weight z ≠ 0)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c U)
    (hK : ContDiffOn ℝ (∞ : WithTop ℕ∞) K U)
    (hm : ContDiffOn ℝ (∞ : WithTop ℕ∞) m U)
    (hrel : ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → MuRelations weight c K m z) :
    ∀ z ∈ U, MuRelations weight c K m z := by
  have hmi (k : Fin 2) := (contDiffOn_piLp 2).mp hm k
  have hci (k : Fin 2) := ((contDiffOn_piLp 2).mp hc k).continuousOn
  have hKi (k : Fin 2) := ((contDiffOn_piLp 2).mp hK k).continuousOn
  have hd (j : Fin 3) (k : Fin 2) :
      ContinuousOn (fun z => pairDerivative m j z k) U :=
    KerRealStep5RowA7RemovableFillIn789.coord_deriv_continuous U hU
      (fun z => m z k) (hmi k) j
  have hi : ContinuousOn (fun z => (weight z)⁻¹) U := hw.inv₀ hwne
  have hv (k : Fin 2) : EqOn (fun z => pairDerivative m 2 z k)
      (fun z => (weight z)⁻¹ * K z k) U := by
    apply eqOn_of_off_line r U hU _ _ (hd 2 k) (hi.mul (hKi k))
    intro z hz hn
    exact congrArg (fun v : PairValue => v k) (hrel z hz hn).1
  have hcurl : EqOn (fun z => pairDerivative m 1 z 0 - pairDerivative m 0 z 1)
      (fun z => (weight z)⁻¹ * c z 0) U := by
    apply eqOn_of_off_line r U hU _ _ ((hd 1 0).sub (hd 0 1)) (hi.mul (hci 0))
    intro z hz hn
    exact (hrel z hz hn).2.1
  have hdiv : EqOn (fun z => pairDerivative m 0 z 0 + pairDerivative m 1 z 1)
      (fun z => (weight z)⁻¹ * c z 1) U := by
    apply eqOn_of_off_line r U hU _ _ ((hd 0 0).add (hd 1 1)) (hi.mul (hci 1))
    intro z hz hn
    exact (hrel z hz hn).2.2
  intro z hz
  refine ⟨?_, hcurl hz, hdiv hz⟩
  apply PiLp.ext
  intro k
  exact hv k hz

end KerRealLocalSpatialExtension860
