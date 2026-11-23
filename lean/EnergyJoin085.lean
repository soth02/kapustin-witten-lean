/-
Packet 085 parent JOIN of the three helper lanes.

Lane A supplies the integer-winding value law unconditionally and the `W075` law
conditional on the winding-`m` TANGENTIAL rotation law; lane B supplies the
`-pi..pi` character cancellation from those eight identities; lane C supplies the
chart transport from vanishing longitude integrals to a vanishing `sigma_plus`
integral.  The parent supplies the polarisation and the energy conclusion.

The FOUR tangential hypotheses below are lane A's exact unresolved implication and
are carried VISIBLY; nothing else is assumed beyond `sigma_plus`-integrability of
the actual mixed density.
-/
import FiniteAssembly085
import IntegerPhysical085
import MixedCharacter085
import LongitudeIntegral085

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWJoin085

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085 KWFinal085
open KWValueCarrier KWAngularOperator KWSingular035
open scoped RealInnerProductSpace ENNReal

/-- **The mixed sphere integral vanishes for distinct integer windings**, given lane
A's remaining tangential law at every height and longitude. -/
theorem mixed_sphere_integral_zero085
    (p q : Pair084) (r : ℝ) (m n : ℤ) (hmn : m ≠ n)
    (hmp : Mode084 m p r) (hmq : Mode084 n q r)
    (hTp1 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput p.1 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
            + (-Real.sin ((m : ℝ) * φ))
              • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))))
    (hTp2 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput p.2 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
            + Real.cos ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))))
    (hTq1 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput q.1 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos ((n : ℝ) * φ)
              • tangentialTerm (angularOutput q.1 r (omega075 hh0 hh1))
            + (-Real.sin ((n : ℝ) * φ))
              • tangentialTerm (angularOutput q.2 r (omega075 hh0 hh1))))
    (hTq2 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput q.2 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin ((n : ℝ) * φ)
              • tangentialTerm (angularOutput q.1 r (omega075 hh0 hh1))
            + Real.cos ((n : ℝ) * φ)
              • tangentialTerm (angularOutput q.2 r (omega075 hh0 hh1))))
    (hC : Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus) :
    (∫ w : sphere (0 : E3) 1, C085 p q r w ∂σplus) = 0 := by
  refine KWLongInt085.longitude_zero_implies_sphere_zero085 _ hC (fun {t} ht0 ht1 => ?_)
  refine KWMixChar085.mixed_integral_zero085 ht0 ht1 p q r m n hmn
    (fun φ => ?_) (fun φ => ?_) (fun φ => ?_) (fun φ => ?_)
    (fun φ => ?_) (fun φ => ?_) (fun φ => ?_) (fun φ => ?_)
  · simpa [sub_eq_add_neg, neg_smul] using
      KWIntPhys085.W_cov085_R p r m hmp ht0 ht1 φ (hTp1 t ht0 ht1 φ)
  · simpa using KWIntPhys085.W_cov085_I p r m hmp ht0 ht1 φ (hTp2 t ht0 ht1 φ)
  · simpa [sub_eq_add_neg, neg_smul] using
      KWIntPhys085.valueR_cov085 p r m hmp ht0 ht1 φ
  · simpa using KWIntPhys085.valueI_cov085 p r m hmp ht0 ht1 φ
  · simpa [sub_eq_add_neg, neg_smul] using
      KWIntPhys085.W_cov085_R q r n hmq ht0 ht1 φ (hTq1 t ht0 ht1 φ)
  · simpa using KWIntPhys085.W_cov085_I q r n hmq ht0 ht1 φ (hTq2 t ht0 ht1 φ)
  · simpa [sub_eq_add_neg, neg_smul] using
      KWIntPhys085.valueR_cov085 q r n hmq ht0 ht1 φ
  · simpa using KWIntPhys085.valueI_cov085 q r n hmq ht0 ht1 φ

/-- **Two-channel physical energy additivity for distinct integer windings**, with
every supplier discharged except lane A's tangential law and the integrability of
the actual mixed density. -/
theorem two_channel_energy085
    (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (m n : ℤ) (hmn : m ≠ n)
    (hmp : Mode084 m p r) (hmq : Mode084 n q r)
    (hTp1 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput p.1 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
            + (-Real.sin ((m : ℝ) * φ))
              • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))))
    (hTp2 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput p.2 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
            + Real.cos ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))))
    (hTq1 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput q.1 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos ((n : ℝ) * φ)
              • tangentialTerm (angularOutput q.1 r (omega075 hh0 hh1))
            + (-Real.sin ((n : ℝ) * φ))
              • tangentialTerm (angularOutput q.2 r (omega075 hh0 hh1))))
    (hTq2 : ∀ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ),
      tangentialTerm (angularOutput q.2 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin ((n : ℝ) * φ)
              • tangentialTerm (angularOutput q.1 r (omega075 hh0 hh1))
            + Real.cos ((n : ℝ) * φ)
              • tangentialTerm (angularOutput q.2 r (omega075 hh0 hh1))))
    (hC : Integrable (fun w : sphere (0 : E3) 1 => C085 p q r w) σplus) :
    E085 (p + q) (pairCore_add085 hp hq) r hr = E085 p hp r hr + E085 q hq r hr :=
  two_channel_of_zero085 p q hp hq r hr hC
    (mixed_sphere_integral_zero085 p q r m n hmn hmp hmq hTp1 hTp2 hTq1 hTq2 hC)

end KWJoin085
