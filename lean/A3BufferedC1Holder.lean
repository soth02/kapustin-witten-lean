import A3HeightHolder
import A3InitialHolderData
import A3RotationHolder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace KWA3BufferedC1Holder
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWA3HolderSpace
open KWA3InitialHolderData KWA3HeightHolderNormalization Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite-coordinate operator estimate, with its norm-conversion constant. -/
theorem four_basis_norm (L : Point →L[ℝ] E) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j : Fin 4, ‖L (Pi.single j 1)‖ ≤ B) : ‖L‖ ≤ 4*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz : z = ∑ j : Fin 4, (z j) • (Pi.single j (1:ℝ) : Point) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  calc
    ‖∑ j : Fin 4, L ((z j) • (Pi.single j (1:ℝ) : Point))‖ ≤
        ∑ j : Fin 4, ‖L ((z j) • (Pi.single j (1:ℝ) : Point))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, ‖z‖*B := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul,norm_smul]
      exact mul_le_mul (norm_le_pi_norm z j) (h j) (norm_nonneg _) (norm_nonneg z)
    _ = (4*B)*‖z‖ := by simp; ring

theorem comparable_height_power (e : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p q : Point, 0 < p 3 →
      dist p q ≤ p 3/2 → (q 3)^e ≤ D*(p 3)^e := by
  obtain ⟨L,hL,hLip⟩ := KWA3HolderWeight.rpow_ratio_lipschitz e
  refine ⟨1+L,by positivity,?_⟩
  intro p q hp hpq
  have hr := height_ratio_close p q hp hpq
  have hq : 0 < q 3 := by
    have := (le_div_iff₀ hp).1 hr.1.1
    linarith
  have hd : |q 3/p 3-1| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hr.1.1,hr.1.2]
  have he : (q 3/p 3)^e ≤ 1+L := by
    have hh := (le_abs_self ((q 3/p 3)^e-1)).trans
      ((hLip _ hr.1).trans (mul_le_mul_of_nonneg_left hd hL))
    linarith
  have he' := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.le e)
  rwa [Real.div_rpow hq.le hp.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp e).ne'] at he'

/-- A buffer lets the mean-value segment leave K while staying in the region
where actual derivatives are bounded. K itself need not be convex. -/
theorem weightedHolder_of_buffered_C1
    (K : Set BoundaryPoint) (r eta a gamma C : ℝ)
    (hr : 0 < r) (heta : 0 < eta) (hgamma : 0 < gamma) (hg1 : gamma ≤ 1)
    (hC : 0 ≤ C) (f : Point → E)
    (hf : ∀ p, boundaryPoint p ∈ cthickening r K → 0 < p 3 → p 3 < eta →
      DifferentiableAt ℝ f p)
    (hv : ∀ p, boundaryPoint p ∈ cthickening r K → 0 < p 3 → p 3 < eta →
      ‖f p‖ ≤ C*(p 3)^a)
    (hdf : ∀ p, boundaryPoint p ∈ cthickening r K → 0 < p 3 → p 3 < eta →
      ‖fderiv ℝ f p‖ ≤ C*(p 3)^(a-1)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ WeightedHolderOn (heightWindow K t) a gamma f := by
  let t := min 1 (min r (eta/2))
  have ht : 0 < t := lt_min zero_lt_one (lt_min hr (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : t ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hte : t ≤ eta/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D,hD,hpower⟩ := comparable_height_power (a-1)
  refine ⟨t,ht,ht1,KWA3HeightHolder.weightedHolder_of_raw
    (heightWindow_height K t ht1) a gamma C (C*D) hgamma hg1 hC (by positivity) f ?_ ?_⟩
  · intro p hp
    exact hv p (self_subset_cthickening K hp.1) hp.2.1 (by linarith [hp.2.2])
  · intro p hp q hq hpq
    have hy := hp.2.1
    let S := closedBall p (p 3/8)
    have hS : ∀ z ∈ S, boundaryPoint z ∈ cthickening r K ∧ 0 < z 3 ∧ z 3 < eta := by
      intro z hz
      have hzdist : dist p z ≤ p 3/8 := by simpa only [S,mem_closedBall,dist_comm] using hz
      have hb : dist (boundaryPoint z) (boundaryPoint p) ≤ r := by
        calc
          _ ≤ dist z p := KWA3RotationHolder.boundaryPoint_dist_le z p
          _ = dist p z := dist_comm _ _
          _ ≤ p 3/8 := hzdist
          _ ≤ r := by linarith [hp.2.2]
      have hc : |p 3-z 3| ≤ dist p z := by
        simpa only [Pi.sub_apply,Real.norm_eq_abs,dist_eq_norm] using
          norm_le_pi_norm (p-z) (3 : Fin 4)
      have hc' := abs_le.mp (hc.trans hzdist)
      exact ⟨mem_cthickening_of_dist_le _ _ _ _ hp.1 hb,by linarith,by linarith [hp.2.2]⟩
    have hDiff : ∀ z ∈ S, DifferentiableAt ℝ f z :=
      fun z hz => hf z (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2
    have hDbound : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ (C*D)*(p 3)^(a-1) := by
      intro z hz
      have hzdist : dist p z ≤ p 3/8 := by simpa only [S,mem_closedBall,dist_comm] using hz
      calc
        _ ≤ C*(z 3)^(a-1) := hdf z (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2
        _ ≤ C*(D*(p 3)^(a-1)) := mul_le_mul_of_nonneg_left
          (hpower p z hy (by linarith)) hC
        _ = _ := by ring
    have hps : p ∈ S := mem_closedBall_self (by positivity)
    have hqs : q ∈ S := by
      simp only [S,mem_closedBall,dist_comm]
      linarith
    have hLip := (convex_closedBall p (p 3/8)).norm_image_sub_le_of_norm_fderiv_le
      hDiff hDbound hqs hps
    have hr0 : 0 ≤ dist p q/p 3 := div_nonneg dist_nonneg hy.le
    have hr1 : dist p q/p 3 ≤ 1 := (div_le_iff₀ hy).2 (by linarith)
    have hpow := ratio_le_holder gamma _ hgamma hg1 hr0 hr1
    have hid : (p 3)^(a-1) = (p 3)^a/p 3 := by
      rw [Real.rpow_sub hy,Real.rpow_one]
    calc
      ‖f p-f q‖ ≤ ((C*D)*(p 3)^(a-1))*dist p q := by
        simpa only [dist_eq_norm] using hLip
      _ = (C*D)*(p 3)^a*(dist p q/p 3) := by rw [hid]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end KWA3BufferedC1Holder
