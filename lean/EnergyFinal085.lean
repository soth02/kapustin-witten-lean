/-
Packet 085 parent join (hypothesis-first, accepted 079 pattern).

`pointwise_polarization085` and the conditional theorems below introduce NO
premise beyond the explicitly displayed hypotheses.  Every hypothesis is either
(a) an accepted 079 lane statement, discharged at the bottom of this file, or
(b) a physical linearity / integrability / lane supplier statement, which stays
VISIBLE in the statement until its owning lane returns a compiled proof.

Nothing here assumes energy additivity, a Fourier expansion, a sign, or the
vanishing of any mixed integral: the mixed integral is carried symbolically.
-/
import EnergyData085
import IntegerFinal084

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWFinal085

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085
open KWValueCarrier KWAngularOperator
open scoped RealInnerProductSpace ENNReal

/-! ## 0. The two physical linearity suppliers, as named abbreviations -/

/-- Pointwise additivity of the literal physical density map `W075`. -/
def WAdd085 : Prop :=
  ∀ (v u : SliceCorrection), SliceCore v → SliceCore u →
    ∀ (s : ℝ) (w : sphere (0 : E3) 1),
      W075 (v + u) s w = W075 v s w + W075 u s w

/-- Pointwise additivity of the literal physical value map. -/
def VAdd085 : Prop :=
  ∀ (v u : SliceCorrection) (s : ℝ) (w : sphere (0 : E3) 1),
    valueOutput (v + u) s w = valueOutput v s w + valueOutput u s w

/-- Pointwise homogeneity of the literal physical density map `W075`. -/
def WSmul085 : Prop :=
  ∀ (c : ℝ) (v : SliceCorrection), SliceCore v →
    ∀ (s : ℝ) (w : sphere (0 : E3) 1),
      W075 (c • v) s w = c • W075 v s w

/-- Pointwise homogeneity of the literal physical value map. -/
def VSmul085 : Prop :=
  ∀ (c : ℝ) (v : SliceCorrection) (s : ℝ) (w : sphere (0 : E3) 1),
    valueOutput (c • v) s w = c • valueOutput v s w

/-! ## 1. The exact pointwise polarisation identity -/

/-- **Pointwise polarisation.**  The summed physical density of a sum of pairs is the
sum of the two densities plus the literal frozen mixed density `C085`.  This is an
identity of the ORIGINAL signed integrand, with the actual Hilbert norm and inner
product; no integration, sign or mode hypothesis is used. -/
theorem pointwise_polarization085 (hW : WAdd085) (hV : VAdd085)
    (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (w : sphere (0 : E3) 1) :
    D085 (p + q) r w = D085 p r w + D085 q r w + C085 p q r w := by
  simp only [D085, C085, E075, Prod.fst_add, Prod.snd_add,
    hW p.1 q.1 hp.1 hq.1 r w, hW p.2 q.2 hp.2 hq.2 r w, hV p.1 q.1 r w, hV p.2 q.2 r w,
    KWAngularOperator.gammaFiber_add, inner_add_left, inner_add_right,
    norm_add_sq_real]
  ring

/-- **Pointwise homogeneity.**  The summed physical density is quadratic in the pair. -/
theorem pointwise_smul085 (hW : WSmul085) (hV : VSmul085)
    (c : ℝ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (w : sphere (0 : E3) 1) :
    D085 (c • p) r w = c ^ 2 * D085 p r w := by
  simp only [D085, E075, Prod.smul_fst, Prod.smul_snd,
    hW c p.1 hp.1 r w, hW c p.2 hp.2 r w, hV c p.1 r w, hV c p.2 r w,
    KWAngularOperator.gammaFiber_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-! ## 2. The integrated polarisation -/

/-- **Integrated polarisation.**  Uses only: the accepted 079 `Q`-identification and
`E075` integrability suppliers, the two physical linearity suppliers, and the
integrability of the actual mixed density.  The mixed integral is NOT assumed to
vanish. -/
theorem conditional_polarization085
    (hQ : ∀ (v : SliceCorrection) (hv : SliceCore v) (s : ℝ) (hs : 0 < s),
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hs)
        = ∫ w : sphere (0 : E3) 1, E075 v s w ∂σplus)
    (hI : ∀ (v : SliceCorrection) (_hv : SliceCore v) (s : ℝ) (_hs : 0 < s),
      Integrable (fun w : sphere (0 : E3) 1 => E075 v s w) σplus)
    (hW : WAdd085) (hV : VAdd085)
    (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (hpq : PairCore084 (p + q)) (r : ℝ) (hr : 0 < r)
    (hC : Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus) :
    E085 (p + q) hpq r hr
      = E085 p hp r hr + E085 q hq r hr
        + ∫ w : sphere (0 : E3) 1, C085 p q r w ∂σplus := by
  have hDp : Integrable (fun w : sphere (0 : E3) 1 => D085 p r w) σplus :=
    (hI p.1 hp.1 r hr).add (hI p.2 hp.2 r hr)
  have hDq : Integrable (fun w : sphere (0 : E3) 1 => D085 q r w) σplus :=
    (hI q.1 hq.1 r hr).add (hI q.2 hq.2 r hr)
  have hsum : E085 (p + q) hpq r hr
      = ∫ w : sphere (0 : E3) 1, D085 (p + q) r w ∂σplus := by
    simp only [E085, D085, hQ _ hpq.1 r hr, hQ _ hpq.2 r hr]
    exact (integral_add (hI _ hpq.1 r hr) (hI _ hpq.2 r hr)).symm
  have hp' : E085 p hp r hr = ∫ w : sphere (0 : E3) 1, D085 p r w ∂σplus := by
    simp only [E085, D085, hQ _ hp.1 r hr, hQ _ hp.2 r hr]
    exact (integral_add (hI _ hp.1 r hr) (hI _ hp.2 r hr)).symm
  have hq' : E085 q hq r hr = ∫ w : sphere (0 : E3) 1, D085 q r w ∂σplus := by
    simp only [E085, D085, hQ _ hq.1 r hr, hQ _ hq.2 r hr]
    exact (integral_add (hI _ hq.1 r hr) (hI _ hq.2 r hr)).symm
  rw [hsum, hp', hq']
  have hpt : (fun w : sphere (0 : E3) 1 => D085 (p + q) r w)
      = fun w : sphere (0 : E3) 1 => (D085 p r w + D085 q r w) + C085 p q r w := by
    funext w; exact pointwise_polarization085 hW hV p q hp hq r w
  have hDpq : Integrable (fun w : sphere (0 : E3) 1 => D085 p r w + D085 q r w) σplus :=
    hDp.add hDq
  rw [hpt, integral_add hDpq hC, integral_add hDp hDq]

/-! ## 3. The two-channel consumer, conditional on the lanes -/

/-- **Two-channel physical energy additivity**, conditional on the displayed
suppliers plus the vanishing of the actual mixed sphere integral (lanes A+B+C). -/
theorem conditional_two_channel085
    (hQ : ∀ (v : SliceCorrection) (hv : SliceCore v) (s : ℝ) (hs : 0 < s),
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hs)
        = ∫ w : sphere (0 : E3) 1, E075 v s w ∂σplus)
    (hI : ∀ (v : SliceCorrection) (_hv : SliceCore v) (s : ℝ) (_hs : 0 < s),
      Integrable (fun w : sphere (0 : E3) 1 => E075 v s w) σplus)
    (hW : WAdd085) (hV : VAdd085)
    (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (hpq : PairCore084 (p + q)) (r : ℝ) (hr : 0 < r)
    (hC : Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus)
    (hzero : (∫ w : sphere (0 : E3) 1, C085 p q r w ∂σplus) = 0) :
    E085 (p + q) hpq r hr = E085 p hp r hr + E085 q hq r hr := by
  rw [conditional_polarization085 hQ hI hW hV p q hp hq hpq r hr hC, hzero, add_zero]

/-- **Scalar square homogeneity** of the actual pair energy. -/
theorem conditional_smul_energy085
    (hQ : ∀ (v : SliceCorrection) (hv : SliceCore v) (s : ℝ) (hs : 0 < s),
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hs)
        = ∫ w : sphere (0 : E3) 1, E075 v s w ∂σplus)
    (hI : ∀ (v : SliceCorrection) (_hv : SliceCore v) (s : ℝ) (_hs : 0 < s),
      Integrable (fun w : sphere (0 : E3) 1 => E075 v s w) σplus)
    (hW : WSmul085) (hV : VSmul085)
    (c : ℝ) (p : Pair084) (hp : PairCore084 p) (hcp : PairCore084 (c • p))
    (r : ℝ) (hr : 0 < r) :
    E085 (c • p) hcp r hr = c ^ 2 * E085 p hp r hr := by
  have hp' : E085 p hp r hr = ∫ w : sphere (0 : E3) 1, D085 p r w ∂σplus := by
    simp only [E085, D085, hQ _ hp.1 r hr, hQ _ hp.2 r hr]
    exact (integral_add (hI _ hp.1 r hr) (hI _ hp.2 r hr)).symm
  have hcp' : E085 (c • p) hcp r hr
      = ∫ w : sphere (0 : E3) 1, D085 (c • p) r w ∂σplus := by
    simp only [E085, D085, hQ _ hcp.1 r hr, hQ _ hcp.2 r hr]
    exact (integral_add (hI _ hcp.1 r hr) (hI _ hcp.2 r hr)).symm
  have hpt : (fun w : sphere (0 : E3) 1 => D085 (c • p) r w)
      = fun w : sphere (0 : E3) 1 => c ^ 2 * D085 p r w := by
    funext w; exact pointwise_smul085 hW hV c p hp r w
  rw [hcp', hpt, integral_const_mul, hp']

end KWFinal085
