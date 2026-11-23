/-
Packet 085 finite assembly: bilinearity of the frozen mixed density `C085` and the
finite real-weighted projector energy identity.

The finite induction is justified by BILINEARITY plus PAIRWISE mixed vanishing; a
sum of different modes is never treated as if it were itself one mode.
-/
import Linearity085

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWFinal085

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085
open KWValueCarrier KWAngularOperator
open scoped RealInnerProductSpace ENNReal

variable {r : ℝ}

/-! ## 1. Pointwise bilinearity of the frozen mixed density -/

theorem C085_add_right {x y y' : Pair084} (hy : PairCore084 y) (hy' : PairCore084 y')
    (r : ℝ) (w : sphere (0 : E3) 1) :
    C085 x (y + y') r w = C085 x y r w + C085 x y' r w := by
  simp only [C085, Prod.fst_add, Prod.snd_add,
    wadd085 y.1 y'.1 hy.1 hy'.1 r w, wadd085 y.2 y'.2 hy.2 hy'.2 r w,
    vadd085 y.1 y'.1 r w, vadd085 y.2 y'.2 r w,
    KWAngularOperator.gammaFiber_add, inner_add_left, inner_add_right]
  ring

theorem C085_smul_right (c : ℝ) {x y : Pair084} (hy : PairCore084 y)
    (r : ℝ) (w : sphere (0 : E3) 1) :
    C085 x (c • y) r w = c * C085 x y r w := by
  simp only [C085, Prod.smul_fst, Prod.smul_snd,
    wsmul085 c y.1 hy.1 r w, wsmul085 c y.2 hy.2 r w,
    vsmul085 c y.1 r w, vsmul085 c y.2 r w,
    KWAngularOperator.gammaFiber_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem C085_zero_right (x : Pair084) (r : ℝ) (w : sphere (0 : E3) 1) :
    C085 x (0 : Pair084) r w = 0 := by
  have h0 : ((0 : ℝ) • (0 : Pair084)) = (0 : Pair084) := by simp
  have := C085_smul_right (x := x) (y := (0 : Pair084)) 0
    ⟨KWAngularCoreLinear.sliceCore_zero, KWAngularCoreLinear.sliceCore_zero⟩ r w
  rw [h0] at this
  simpa using this

/-- Proof-irrelevant transport of `E085` along an equality of pairs. -/
theorem E085_congr {p q : Pair084} (h : p = q) (hp : PairCore084 p) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) : E085 p hp r hr = E085 q hq r hr := by
  subst h; rfl

/-! ## 2. Core admission of finite weighted families -/

theorem pairCore_zero085 : PairCore084 (0 : Pair084) :=
  ⟨KWAngularCoreLinear.sliceCore_zero, KWAngularCoreLinear.sliceCore_zero⟩

theorem pairCore_sum085 (P : ℤ → Pair084) (hP : ∀ m, PairCore084 (P m)) (a : ℤ → ℝ) :
    ∀ s : Finset ℤ, PairCore084 (∑ m ∈ s, a m • P m) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using pairCore_zero085
  | insert k t hk ih =>
      rw [Finset.sum_insert hk]
      exact pairCore_add085 (pairCore_smul085 (a k) (hP k)) ih

/-! ## 3. The mixed integral against a finite family -/

theorem mixed_sum_zero085 (P : ℤ → Pair084) (hP : ∀ m, PairCore084 (P m)) (a : ℤ → ℝ)
    (r : ℝ) (x : Pair084)
    (hCint : ∀ y : Pair084, PairCore084 y →
      Integrable (fun w : sphere (0 : E3) 1 => C085 x y r w) σplus)
    (s : Finset ℤ)
    (hmix : ∀ m ∈ s, (∫ w : sphere (0 : E3) 1, C085 x (a m • P m) r w ∂σplus) = 0) :
    (∫ w : sphere (0 : E3) 1, C085 x (∑ m ∈ s, a m • P m) r w ∂σplus) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simp [C085_zero_right]
  | insert k t hk ih =>
      have hkt : PairCore084 (a k • P k) := pairCore_smul085 (a k) (hP k)
      have htt : PairCore084 (∑ m ∈ t, a m • P m) := pairCore_sum085 P hP a t
      have hsplit : (fun w : sphere (0 : E3) 1 =>
          C085 x ((a k • P k) + ∑ m ∈ t, a m • P m) r w)
          = fun w : sphere (0 : E3) 1 =>
              C085 x (a k • P k) r w + C085 x (∑ m ∈ t, a m • P m) r w := by
        funext w; exact C085_add_right hkt htt r w
      rw [Finset.sum_insert hk, hsplit,
        integral_add (hCint _ hkt) (hCint _ htt),
        hmix k (Finset.mem_insert_self k t),
        ih (fun m hm => hmix m (Finset.mem_insert_of_mem hm))]
      norm_num

/-! ## 4. The finite real-weighted projector energy identity -/

/-- **Finite weighted energy identity**, conditional on: integrability of every
actual mixed density in the family, and PAIRWISE vanishing of the mixed sphere
integrals of DISTINCT members.  The weights enter squared. -/
theorem finite_energy085 (P : ℤ → Pair084) (hP : ∀ m, PairCore084 (P m)) (a : ℤ → ℝ)
    (r : ℝ) (hr : 0 < r)
    (hCint : ∀ x y : Pair084, PairCore084 x → PairCore084 y →
      Integrable (fun w : sphere (0 : E3) 1 => C085 x y r w) σplus)
    (s : Finset ℤ)
    (hmix : ∀ k ∈ s, ∀ m ∈ s, k ≠ m →
      (∫ w : sphere (0 : E3) 1, C085 (a k • P k) (a m • P m) r w ∂σplus) = 0) :
    E085 (∑ m ∈ s, a m • P m) (pairCore_sum085 P hP a s) r hr
      = ∑ m ∈ s, (a m) ^ 2 * E085 (P m) (hP m) r hr := by
  induction s using Finset.induction_on with
  | empty =>
      have hz0 : ((0 : ℝ) • (0 : Pair084)) = (0 : Pair084) := smul_zero 0
      have h1 := smul_energy085 (0 : ℝ) (0 : Pair084) pairCore_zero085 r hr
      rw [E085_congr hz0 (pairCore_smul085 (0 : ℝ) pairCore_zero085) pairCore_zero085 r hr] at h1
      have h0 : E085 (0 : Pair084) pairCore_zero085 r hr = 0 := by simpa using h1
      rw [E085_congr (Finset.sum_empty) (pairCore_sum085 P hP a ∅) pairCore_zero085 r hr, h0,
        Finset.sum_empty]
  | insert k t hk ih =>
      have hkt : PairCore084 (a k • P k) := pairCore_smul085 (a k) (hP k)
      have htt : PairCore084 (∑ m ∈ t, a m • P m) := pairCore_sum085 P hP a t
      have hz : (∫ w : sphere (0 : E3) 1,
          C085 (a k • P k) (∑ m ∈ t, a m • P m) r w ∂σplus) = 0 :=
        mixed_sum_zero085 P hP a r (a k • P k) (fun y hy => hCint _ y hkt hy) t
          (fun m hm => hmix k (Finset.mem_insert_self k t) m
            (Finset.mem_insert_of_mem hm) (by rintro rfl; exact hk hm))
      have hadd : E085 ((a k • P k) + ∑ m ∈ t, a m • P m)
            (pairCore_add085 hkt htt) r hr
          = E085 (a k • P k) hkt r hr + E085 (∑ m ∈ t, a m • P m) htt r hr :=
        two_channel_of_zero085 _ _ hkt htt r hr (hCint _ _ hkt htt) hz
      have hsm : E085 (a k • P k) hkt r hr = (a k) ^ 2 * E085 (P k) (hP k) r hr :=
        smul_energy085 (a k) (P k) (hP k) r hr
      have hEq : (∑ m ∈ insert k t, a m • P m) = (a k • P k) + ∑ m ∈ t, a m • P m :=
        Finset.sum_insert hk
      rw [E085_congr hEq (pairCore_sum085 P hP a (insert k t))
            (pairCore_add085 hkt htt) r hr,
        hadd, hsm,
        ih (fun k' hk' m hm hkm => hmix k' (Finset.mem_insert_of_mem hk') m
          (Finset.mem_insert_of_mem hm) hkm),
        Finset.sum_insert hk]

end KWFinal085
