/-
Packet 085 supplier discharge: the two accepted 079 energy suppliers and the four
physical linearity suppliers of `EnergyFinal085`.

Nothing new is assumed here.  Each theorem is either a direct instance of an
accepted declaration or a `simp only` expansion of the frozen definitions through
accepted componentwise linearity lemmas.
-/
import EnergyFinal085
import SingularEnergy037

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWFinal085

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085
open KWValueCarrier KWAngularOperator
open scoped RealInnerProductSpace ENNReal

/-! ## 1. The accepted 079 energy suppliers -/

theorem hQ085 : ∀ (v : SliceCorrection) (hv : SliceCore v) (s : ℝ) (hs : 0 < s),
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hs)
      = ∫ w : sphere (0 : E3) 1, E075 v s w ∂σplus :=
  fun _ hv _ hs => KWLaneA079.core_Q_eq_integral_E075_079 hv hs

theorem hI085 : ∀ (v : SliceCorrection) (_hv : SliceCore v) (s : ℝ) (_hs : 0 < s),
    Integrable (fun w : sphere (0 : E3) 1 => E075 v s w) σplus :=
  fun _ hv _ hs => KWLaneA079.integrable_E075_079 hv hs

/-! ## 2. The four physical linearity suppliers -/

theorem vadd085 : VAdd085 :=
  fun v u s w => KWAngularCoreLinear.valueOutput_add v u s w

theorem vsmul085 : VSmul085 :=
  fun c v s w => KWAngularCoreLinear.valueOutput_smul c v s w

theorem wadd085 : WAdd085 := by
  intro v u hv hu s w
  simp only [W075, KWSingular035.S,
    KWAngularCoreLinear.angularOutput_add hv hu,
    KWAngularCoreLinear.valueOutput_add,
    KWAngularOperator.tangentialTerm_add,
    KWSingular037.M_add, KWActualRot077.R042_add077, smul_add]
  abel

theorem wsmul085 : WSmul085 := by
  intro c v hv s w
  simp only [W075, KWSingular035.S,
    KWAngularCoreLinear.angularOutput_smul c hv,
    KWAngularCoreLinear.valueOutput_smul,
    KWAngularOperator.tangentialTerm_smul,
    KWSingular037.M_smul, KWActualRot077.R042_smul077, smul_add,
    smul_comm ((w : E3) 2)⁻¹ c]

/-! ## 3. Core admission of sums and scalar multiples of pairs -/

theorem pairCore_add085 {p q : Pair084} (hp : PairCore084 p) (hq : PairCore084 q) :
    PairCore084 (p + q) :=
  ⟨KWAngularCoreLinear.sliceCore_add hp.1 hq.1,
   KWAngularCoreLinear.sliceCore_add hp.2 hq.2⟩

theorem pairCore_smul085 (c : ℝ) {p : Pair084} (hp : PairCore084 p) :
    PairCore084 (c • p) :=
  ⟨KWAngularCoreLinear.sliceCore_smul c hp.1,
   KWAngularCoreLinear.sliceCore_smul c hp.2⟩

/-! ## 4. The polarisation identity with every discharged supplier removed -/

/-- **Integrated polarisation, suppliers discharged.**  The only remaining
hypothesis is the integrability of the ACTUAL mixed density; no linearity,
`Q`-identification or `E075`-integrability premise survives. -/
theorem polarization085
    (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r)
    (hC : Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus) :
    E085 (p + q) (pairCore_add085 hp hq) r hr
      = E085 p hp r hr + E085 q hq r hr
        + ∫ w : sphere (0 : E3) 1, C085 p q r w ∂σplus :=
  conditional_polarization085 hQ085 hI085 wadd085 vadd085 p q hp hq
    (pairCore_add085 hp hq) r hr hC

/-- **Two-channel physical energy additivity, suppliers discharged.**  Only the two
genuine lane obligations remain: integrability of the actual mixed density, and the
vanishing of its `σplus` integral. -/
theorem two_channel_of_zero085
    (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r)
    (hC : Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus)
    (hzero : (∫ w : sphere (0 : E3) 1, C085 p q r w ∂σplus) = 0) :
    E085 (p + q) (pairCore_add085 hp hq) r hr = E085 p hp r hr + E085 q hq r hr := by
  rw [polarization085 p q hp hq r hr hC, hzero, add_zero]

/-- **Scalar square homogeneity, suppliers discharged.** -/
theorem smul_energy085 (c : ℝ) (p : Pair084) (hp : PairCore084 p)
    (r : ℝ) (hr : 0 < r) :
    E085 (c • p) (pairCore_smul085 c hp) r hr = c ^ 2 * E085 p hp r hr :=
  conditional_smul_energy085 hQ085 hI085 wsmul085 vsmul085 c p hp
    (pairCore_smul085 c hp) r hr

end KWFinal085
