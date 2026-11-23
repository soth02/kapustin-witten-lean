import Input3PeriodicCubeFTC

open Set MeasureTheory CubeOrthogonality1160
open Input3PeriodicCubeFTC (Space)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

private theorem opp (i : Fin 3) (u : Fin 2 → ℝ) :
    (i.insertNth (3 : ℝ) u : Space) = (i.insertNth (-3:ℝ) u : Space) + (Pi.single i 6 : Space) := by
  ext k
  refine i.succAboveCases ?_ (fun j => ?_) k
  · simp
    norm_num
  · simp [Pi.single_apply, i.succAbove_ne]

theorem integral_partial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : Fin 3) {f : Space → E} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x i, f (x + Pi.single i (6:ℝ)) = f x) :
    ∫ x in Q 3, fderiv ℝ f x (Pi.single j 1) = 0 := by
  let a : Space := fun _ => -3
  let b : Space := fun _ => 3
  let F (i : Fin 3) : Space → E := if i = j then f else 0
  let D (i : Fin 3) (x : Space) : Space →L[ℝ] E := if i = j then fderiv ℝ f x else 0
  have hsum (x : Space) : (∑ i : Fin 3, D i x (Pi.single i 1)) = fderiv ℝ f x (Pi.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp [D]
    · intro i _ hi; simp [D,hi]
    · simp
  have hF (i : Fin 3) : ContinuousOn (F i) (Icc a b) := by
    by_cases h : i = j
    · simpa [F,h] using hf.continuous.continuousOn (s := Icc a b)
    · simpa [F,h] using (continuousOn_const (c := (0:E)) (s := Icc a b))
  have hD (x : Space) (i : Fin 3) : HasFDerivAt (F i) (D i x) x := by
    by_cases h : i = j
    · simpa [F,D,h] using (hf.differentiable (by simp) x).hasFDerivAt
    · simpa [F,D,h] using (hasFDerivAt_const (𝕜 := ℝ) (0:E) x)
  have hI : IntegrableOn (fun x => ∑ i : Fin 3, D i x (Pi.single i 1)) (Icc a b) := by
    simp only [hsum]
    exact ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have he := integral_divergence_of_hasFDerivWithinAt_off_countable' (n := 2) a b
    (fun i => by norm_num [a,b]) F D ∅ countable_empty hF (fun x _ i => hD x i) hI
  have hface (i : Fin 3) (u : Fin 2 → ℝ) :
      F i (i.insertNth (b i) u) = F i (i.insertNth (a i) u) := by
    by_cases hij : i = j
    · simpa only [F,if_pos hij,b,a,opp] using hp (i.insertNth (-3:ℝ) u) i
    · simp [F,hij]
  simp only [hsum,hface,sub_self,Finset.sum_const_zero] at he
  have hQ : Q 3 =ᵐ[volume] Icc a b := by
    rw [Q_eq, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rwa [setIntegral_congr_set hQ]

end Input3ModeCommutation
