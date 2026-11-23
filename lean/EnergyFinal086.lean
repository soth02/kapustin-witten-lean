/-
Packet 086, parent item 4c/5: the UNCONDITIONAL physical consumers.

Every analytic premise of the accepted packet-085 assembly is discharged here:

* the four tangential rotation hypotheses of `KWJoin085.two_channel_energy085`
  and `KWJoin085.mixed_sphere_integral_zero085`, from the packet-086 lanes A
  (height derivative) and B (azimuth derivative + winding-`m` `liftB`
  transport) through the parent join `KWTanJoin086.T_cov086_R/I`;
* the mixed-density integrability `hC`, from `KWMixInt086.integrable_C085`;
* the winding-`m` mode law of the actual and scaled projectors, from lane C.

Nothing about the ORIGINAL objects changes: `E085` is still the sum of the two
actual graph `Q` energies at one common positive radius, `σplus` is still the
hemisphere area measure, and `ValueVec` still carries the real Hilbert norm.
-/
import MixedIntegrability086
import TangentialJoin086
import IntegerHeight086
import IntegerAzimuth086
import ProjectedModes086

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWFinal086

open MeasureTheory Measure Metric Set
open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWModeRot076 KWInteger084
open KWEnergy085 KWFinal085 KWIntPhys085 KWData086
open scoped RealInnerProductSpace ENNReal

/-! ## 1. The two winding-`m` tangential rotation laws, suppliers discharged -/

/-- **Unconditional winding-`m` tangential law, first field.** -/
theorem tangential_cov086_R (q : Pair084) (hq : PairCore084 q) (m : ℤ) (r : ℝ)
    (hm : Mode084 m q r) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    tangentialTerm (angularOutput q.1 r (w076 hh0 hh1 φ))
      = UH076 φ (Real.cos ((m : ℝ) * φ)
            • tangentialTerm (angularOutput q.1 r (omega075 hh0 hh1))
          + (-Real.sin ((m : ℝ) * φ))
            • tangentialTerm (angularOutput q.2 r (omega075 hh0 hh1))) :=
  KWTanJoin086.T_cov086_R q hq m r hh0 hh1 φ
    (fun ψ j => KWHeightM086.height086_R q hq m r hm hh0 hh1 ψ j)
    (fun ψ j => KWAzimuthM086.azimuth086_R q m r hm hh0 hh1 ψ j)
    (fun ψ j => KWHeightM086.height086_I q hq m r hm hh0 hh1 ψ j)
    (fun ψ j => KWAzimuthM086.azimuth086_I q m r hm hh0 hh1 ψ j)
    (KWAzimuthM086.liftB086_R m φ (uMer085 q r h) (vMer085 q r h))

/-- **Unconditional winding-`m` tangential law, second field.** -/
theorem tangential_cov086_I (q : Pair084) (hq : PairCore084 q) (m : ℤ) (r : ℝ)
    (hm : Mode084 m q r) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    tangentialTerm (angularOutput q.2 r (w076 hh0 hh1 φ))
      = UH076 φ (Real.sin ((m : ℝ) * φ)
            • tangentialTerm (angularOutput q.1 r (omega075 hh0 hh1))
          + Real.cos ((m : ℝ) * φ)
            • tangentialTerm (angularOutput q.2 r (omega075 hh0 hh1))) :=
  KWTanJoin086.T_cov086_I q hq m r hh0 hh1 φ
    (fun ψ j => KWHeightM086.height086_R q hq m r hm hh0 hh1 ψ j)
    (fun ψ j => KWAzimuthM086.azimuth086_R q m r hm hh0 hh1 ψ j)
    (fun ψ j => KWHeightM086.height086_I q hq m r hm hh0 hh1 ψ j)
    (fun ψ j => KWAzimuthM086.azimuth086_I q m r hm hh0 hh1 ψ j)
    (KWAzimuthM086.liftB086_I m φ (uMer085 q r h) (vMer085 q r h))

/-! ## 2. The ACTUAL all-integer `W075` covariance -/

/-- **P086 clause 1, first field: unconditional all-integer actual `W075` covariance.** -/
theorem W_cov086_R (q : Pair084) (hq : PairCore084 q) (m : ℤ) (r : ℝ)
    (hm : Mode084 m q r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    W075 q.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • W075 q.1 r (omega075 hh0 hh1)
          + (-Real.sin ((m : ℝ) * φ)) • W075 q.2 r (omega075 hh0 hh1)) :=
  W_cov085_R q r m hm hh0 hh1 φ (tangential_cov086_R q hq m r hm h hh0 hh1 φ)

/-- **P086 clause 1, second field.** -/
theorem W_cov086_I (q : Pair084) (hq : PairCore084 q) (m : ℤ) (r : ℝ)
    (hm : Mode084 m q r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    W075 q.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • W075 q.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • W075 q.2 r (omega075 hh0 hh1)) :=
  W_cov085_I q r m hm hh0 hh1 φ (tangential_cov086_I q hq m r hm h hh0 hh1 φ)

/-! ## 3. Distinct-mode mixed vanishing and pair energy additivity -/

/-- The mixed sphere integral of two ACTUAL core pairs carrying DISTINCT integer
windings vanishes.  No hypothesis beyond core admission and the two mode laws. -/
theorem mixed_zero086 (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (m n : ℤ) (hmn : m ≠ n)
    (hmp : Mode084 m p r) (hmq : Mode084 n q r) :
    (∫ w : sphere (0 : E3) 1, C085 p q r w ∂σplus) = 0 :=
  KWJoin085.mixed_sphere_integral_zero085 p q r m n hmn hmp hmq
    (fun h hh0 hh1 φ => tangential_cov086_R p hp m r hmp h hh0 hh1 φ)
    (fun h hh0 hh1 φ => tangential_cov086_I p hp m r hmp h hh0 hh1 φ)
    (fun h hh0 hh1 φ => tangential_cov086_R q hq n r hmq h hh0 hh1 φ)
    (fun h hh0 hh1 φ => tangential_cov086_I q hq n r hmq h hh0 hh1 φ)
    (KWMixInt086.integrable_C085 p q hp hq r hr)

/-- **P086 clause 2: unconditional distinct-mode pair energy additivity.** -/
theorem two_channel_energy086 (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (m n : ℤ) (hmn : m ≠ n)
    (hmp : Mode084 m p r) (hmq : Mode084 n q r) :
    E085 (p + q) (pairCore_add085 hp hq) r hr = E085 p hp r hr + E085 q hq r hr :=
  two_channel_of_zero085 p q hp hq r hr (KWMixInt086.integrable_C085 p q hp hq r hr)
    (mixed_zero086 p q hp hq r hr m n hmn hmp hmq)

/-! ## 4. The arbitrary finite real-weighted projector energy identity -/

/-- **P086 clause 3: the arbitrary finite real-weighted `pairProj084` identity.**
The weights enter squared; `s` is an arbitrary finite set of integer windings and
`a` an arbitrary real weight function. -/
theorem finite_projector_energy086 (p : Pair084) (hp : PairCore084 p)
    (a : ℤ → ℝ) (r : ℝ) (hr : 0 < r) (s : Finset ℤ) :
    E085 (∑ m ∈ s, a m • pairProj084 m p)
        (pairCore_sum085 (fun m => pairProj084 m p)
          (fun m => KWFinal084.pairProj_core084 m p hp) a s) r hr
      = ∑ m ∈ s, (a m) ^ 2
          * E085 (pairProj084 m p) (KWFinal084.pairProj_core084 m p hp) r hr :=
  finite_energy085 (fun m => pairProj084 m p)
    (fun m => KWFinal084.pairProj_core084 m p hp) a r hr
    (fun x y hx hy => KWMixInt086.integrable_C085 x y hx hy r hr) s
    (fun k _ m _ hkm =>
      mixed_zero086 (a k • pairProj084 k p) (a m • pairProj084 m p)
        (KWProjMode086.pairCore_smul_pairProj086 (a k) k p hp)
        (KWProjMode086.pairCore_smul_pairProj086 (a m) m p hp) r hr k m hkm
        (KWProjMode086.mode_smul_pairProj086 (a k) k p hp r)
        (KWProjMode086.mode_smul_pairProj086 (a m) m p hp r))

/-! ## 5. The literal Fejer specialisation -/

/-- **P086 clause 4: the literal `Fejer084` energy identity.**  Exactly the frozen
Fejer family: `s = Finset.Icc (-N) N` and triangular weights `1 - |m|/(N+1)`. -/
theorem fejer_energy086 (p : Pair084) (hp : PairCore084 p) (N : ℕ) (r : ℝ) (hr : 0 < r) :
    E085 (Fejer084 N p) (KWFinal084.fejer_core084 N p hp) r hr
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 - |(m : ℝ)| / ((N : ℝ) + 1)) ^ 2
            * E085 (pairProj084 m p) (KWFinal084.pairProj_core084 m p hp) r hr := by
  have hEq : Fejer084 N p
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 - |(m : ℝ)| / ((N : ℝ) + 1)) • pairProj084 m p := rfl
  rw [E085_congr hEq (KWFinal084.fejer_core084 N p hp)
    (pairCore_sum085 (fun m => pairProj084 m p)
      (fun m => KWFinal084.pairProj_core084 m p hp)
      (fun m => 1 - |(m : ℝ)| / ((N : ℝ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) r hr]
  exact finite_projector_energy086 p hp
    (fun m => 1 - |(m : ℝ)| / ((N : ℝ) + 1)) r hr (Finset.Icc (-(N : ℤ)) (N : ℤ))

end KWFinal086
