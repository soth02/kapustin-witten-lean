import PuncturePole
import BoundaryLimitComparison

noncomputable section
open Set
open scoped Topology BigOperators
namespace KWFinitePunctureComparison
open KWCoordinateLaplacian KWPuncturePole KWBoundaryLimitComparison

private theorem scaled_slice (f : ℝ → ℝ) (a k : ℝ) (hf : SliceRegular1 f a) :
    SliceRegular1 (fun t => k*f t) a ∧
      deriv (deriv (fun t => k*f t)) a = k * deriv (deriv f) a := by
  have he : deriv (fun t => k*f t) =ᶠ[𝓝 a] (fun t => k*deriv f t) :=
    hf.1.mono (fun t ht => (ht.hasDerivAt.const_mul k).deriv)
  have hs := (hf.2.hasDerivAt.const_mul k).congr_of_eventuallyEq he
  exact ⟨⟨hf.1.mono (fun t ht => ht.const_mul k),hs.differentiableAt⟩,hs.deriv⟩

theorem scaled_regular_laplacian (f : Point → ℝ) (p : Point) (k : ℝ)
    (hf : SliceRegular f p) : SliceRegular (fun t => k*f t) p ∧
      laplacian (fun t => k*f t) p = k * laplacian f p := by
  have hx := scaled_slice (xSlice f p) p.1 k hf.1
  have hw := scaled_slice (wSlice f p) p.2.1 k hf.2.1
  have hy := scaled_slice (ySlice f p) p.2.2 k hf.2.2
  constructor
  · exact ⟨hx.1,hw.1,hy.1⟩
  · change deriv (deriv (fun t => k*xSlice f p t)) p.1 +
      deriv (deriv (fun t => k*wSlice f p t)) p.2.1 +
      deriv (deriv (fun t => k*ySlice f p t)) p.2.2 = _
    rw [hx.2,hw.2,hy.2]
    unfold laplacian
    ring

def poleSum (F : Finset Point) (p : Point) : ℝ := ∑ q ∈ F, pole q p

theorem poleSum_regular_harmonic (F : Finset Point) (p : Point)
    (hp : ∀ q ∈ F, p ≠ q) : SliceRegular (poleSum F) p ∧ laplacian (poleSum F) p = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    change SliceRegular (fun _ => 0) p ∧ laplacian (fun _ => 0) p = 0
    constructor
    · have hz (a : ℝ) : SliceRegular1 (fun _ : ℝ => (0:ℝ)) a := by
        constructor
        · exact Filter.Eventually.of_forall (fun _ => differentiableAt_const 0)
        · simpa only [deriv_const'] using (differentiableAt_const (x := a) (0:ℝ))
      exact ⟨hz _,hz _,hz _⟩
    · change deriv (deriv (fun _ : ℝ => (0:ℝ))) p.1 +
        deriv (deriv (fun _ : ℝ => (0:ℝ))) p.2.1 +
        deriv (deriv (fun _ : ℝ => (0:ℝ))) p.2.2 = 0
      simp only [deriv_const', zero_add]
  | @insert q F hq ih =>
    have hqp := pole_regular_harmonic q p (hp q (Finset.mem_insert_self _ _))
    have hrest := ih (fun r hr => hp r (Finset.mem_insert_of_mem hr))
    have he : poleSum (insert q F) = fun p => pole q p + poleSum F p := by
      funext p
      simp [poleSum,Finset.sum_insert,hq]
    rw [he]
    exact ⟨sliceRegular_add hqp.1 hrest.1, by rw [laplacian_add hqp.1 hrest.1,hqp.2,hrest.2]; norm_num⟩

theorem poleSum_nonnegative (F : Finset Point) (p : Point) : 0 ≤ poleSum F p := by
  exact Finset.sum_nonneg (fun q _ => one_div_nonneg.mpr (Real.sqrt_nonneg _))

theorem poleSum_continuousAt (F : Finset Point) (p : Point)
    (hp : ∀ q ∈ F, p ≠ q) : ContinuousAt (poleSum F) p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact continuousAt_const
  | @insert q F hq ih =>
    have he : poleSum (insert q F) = fun p => pole q p + poleSum F p := by
      funext p
      simp [poleSum,Finset.sum_insert,hq]
    rw [he]
    exact (pole_continuousAt q p (hp q (Finset.mem_insert_self _ _))).add
      (ih (fun r hr => hp r (Finset.mem_insert_of_mem hr)))

theorem pole_dominates (q : Point) (ε B : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[({q}ᶜ : Set Point)] q, B ≤ ε * pole q p := by
  have hc : Continuous (fun p : Point => Real.sqrt (KWQuadraticPerturbation.normSq (p-q))) :=
    Real.continuous_sqrt.comp (KWQuadraticPerturbation.normSq_continuous.comp
      (continuous_id.sub continuous_const))
  have hval : Real.sqrt (KWQuadraticPerturbation.normSq (q-q)) = 0 := by
    simp [KWQuadraticPerturbation.normSq]
  have hM : 0 < |B|+1 := by positivity
  have he : ∀ᶠ p in 𝓝 q, Real.sqrt (KWQuadraticPerturbation.normSq (p-q)) < ε/(|B|+1) := by
    exact hc.continuousAt.eventually (show ∀ᶠ r in 𝓝 (Real.sqrt (KWQuadraticPerturbation.normSq (q-q))),
      r < ε/(|B|+1) by rw [hval]; exact gt_mem_nhds (div_pos hε hM))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with p hp hn
  have hne : p ≠ q := by simpa using hn
  have hr : 0 < Real.sqrt (KWQuadraticPerturbation.normSq (p-q)) := Real.sqrt_pos.mpr (normSq_pos q p hne)
  have hm := (lt_div_iff₀ hM).mp hp
  have hb := le_abs_self B
  have hprod : B * Real.sqrt (KWQuadraticPerturbation.normSq (p-q)) ≤ ε := by nlinarith
  rw [pole, mul_one_div]
  exact (le_div_iff₀ hr).mpr hprod

theorem finite_puncture_comparison (Ω : Set Point) (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (F : Finset Point)
    (hF : ∀ q ∈ F, q ∈ frontier Ω) (h c : Point → ℝ) (B : ℝ)
    (hB : ∀ p ∈ Ω, h p ≤ B) (hc : ContinuousOn h Ω)
    (hr : ∀ p ∈ Ω, SliceRegular h p) (hc0 : ∀ p ∈ Ω, 0 ≤ c p)
    (hineq : ∀ p ∈ Ω, -laplacian h p + c p * h p ≤ 0)
    (hb : ∀ q ∈ frontier Ω, q ∉ F → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ p in 𝓝[Ω] q, h p ≤ δ) :
    ∀ p ∈ Ω, h p ≤ 0 := by
  classical
  have haway : ∀ p ∈ Ω, ∀ q ∈ F, p ≠ q := by
    intro p hp q hq he
    subst p
    exact (hF q hq).2 (by rwa [hΩ.interior_eq])
  have hsreg := fun p hp => poleSum_regular_harmonic F p (haway p hp)
  have hscont : ContinuousOn (poleSum F) Ω :=
    fun p hp => (poleSum_continuousAt F p (haway p hp)).continuousWithinAt
  have hpert : ∀ ε : ℝ, 0 < ε → ∀ p ∈ Ω, h p ≤ ε*poleSum F p := by
    intro ε hε
    have hscaled := fun p hp => scaled_regular_laplacian (poleSum F) p ε (hsreg p hp).1
    have hbound : BoundaryUpperNonpositive Ω (fun p => h p - ε*poleSum F p) := by
      intro q hq δ hδ
      by_cases hqF : q ∈ F
      · have hsub : Ω ⊆ ({q}ᶜ : Set Point) := by
          intro p hp
          simpa using haway p hp q hqF
        have hdom := (pole_dominates q ε B hε).filter_mono (nhdsWithin_mono q hsub)
        filter_upwards [hdom,eventually_mem_nhdsWithin] with p hp hpΩ
        have hsingle : pole q p ≤ poleSum F p :=
          Finset.single_le_sum (f := fun r => pole r p)
            (fun r _ => one_div_nonneg.mpr (Real.sqrt_nonneg _)) hqF
        have hm := mul_le_mul_of_nonneg_left hsingle hε.le
        linarith [hB p hpΩ]
      · filter_upwards [hb q hq hqF δ hδ] with p hp
        exact le_trans (sub_le_self _ (mul_nonneg hε.le (poleSum_nonnegative F p))) hp
    have hpde : ∀ p ∈ Ω, -laplacian (fun p => h p-ε*poleSum F p) p +
        c p * (h p-ε*poleSum F p) ≤ 0 := by
      intro p hp
      rw [laplacian_sub (hr p hp) (hscaled p hp).1, (hscaled p hp).2, (hsreg p hp).2]
      have hn := mul_nonneg (hc0 p hp) (mul_nonneg hε.le (poleSum_nonnegative F p))
      nlinarith [hineq p hp]
    have hle := weak_linear_comparison Ω hΩ hbounded (fun p => h p-ε*poleSum F p) c
      (hc.sub (continuousOn_const.mul hscont))
      (fun p hp => sliceRegular_sub (hr p hp) (hscaled p hp).1) hbound hc0 hpde
    exact fun p hp => sub_nonpos.mp (hle p hp)
  intro p hp
  by_contra hn
  have hpos : 0 < h p := lt_of_not_ge hn
  have hden : 0 < 2*(poleSum F p+1) := by linarith [poleSum_nonnegative F p]
  let ε := h p / (2*(poleSum F p+1))
  have hε : 0 < ε := div_pos hpos hden
  have heq : ε*(2*(poleSum F p+1)) = h p := div_mul_cancel₀ _ (ne_of_gt hden)
  have hle := hpert ε hε p hp
  nlinarith

end KWFinitePunctureComparison
