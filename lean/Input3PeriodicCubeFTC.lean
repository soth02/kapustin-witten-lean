import CubeOrthogonality1160
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
open MeasureTheory Set CubeOrthogonality1160
open scoped ContDiff BigOperators

namespace Input3PeriodicCubeFTC

abbrev Space := Fin 3 → ℝ
abbrev Lattice := Fin 3 → ℤ
def Periodic (f : Space → ℂ) : Prop := ∀ x j, f (x + Pi.single j 6) = f x
noncomputable def pd (j : Fin 3) (f : Space → ℂ) (x : Space) : ℂ :=
  fderiv ℝ f x (Pi.single j 1)

theorem smooth_partial (j : Fin 3) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pd j f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem periodic_partial (j : Fin 3) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : Periodic (pd j f) := by
  intro x i
  have he : (fun p : Space => f (p + Pi.single i 6)) = f := funext (fun p => hp p i)
  have hd := ((hf.differentiable (by simp) _).hasFDerivAt).comp x
    ((hasFDerivAt_id x).add_const (Pi.single i (6:ℝ)))
  change HasFDerivAt (fun p : Space => f (p + Pi.single i 6)) _ x at hd
  rw [he] at hd
  simpa [pd] using congrArg (fun L : Space →L[ℝ] ℂ => L (Pi.single j 1)) hd.fderiv.symm

private theorem opp (i : Fin 3) (u : Fin 2 → ℝ) :
    (i.insertNth (3 : ℝ) u : Space) = (i.insertNth (-3:ℝ) u : Space) + (Pi.single i 6 : Space) := by
  ext k
  refine i.succAboveCases ?_ (fun j => ?_) k
  · simp
    norm_num
  · simp [Pi.single_apply, i.succAbove_ne]

theorem integral_partial_zero (j : Fin 3) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ∫ x in Q 3, pd j f x = 0 := by
  let a : Space := fun _ => -3
  let b : Space := fun _ => 3
  let F (i : Fin 3) : Space → ℂ := if i = j then f else 0
  let D (i : Fin 3) (x : Space) : Space →L[ℝ] ℂ := if i = j then fderiv ℝ f x else 0
  have hsum (x : Space) : (∑ i : Fin 3, D i x (Pi.single i 1)) = pd j f x := by
    rw [Finset.sum_eq_single j]
    · simp [D,pd]
    · intro i _ hi; simp [D,hi]
    · simp
  have hF (i : Fin 3) : ContinuousOn (F i) (Icc a b) := by
    by_cases h : i = j
    · simpa [F,h] using hf.continuous.continuousOn (s := Icc a b)
    · simpa [F,h] using (continuousOn_const (c := (0:ℂ)) (s := Icc a b))
  have hD (x : Space) (i : Fin 3) : HasFDerivAt (F i) (D i x) x := by
    by_cases h : i = j
    · simpa [F,D,h] using (hf.differentiable (by simp) x).hasFDerivAt
    · simpa [F,D,h] using (hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) x)
  have hI : IntegrableOn (fun x => ∑ i : Fin 3, D i x (Pi.single i 1)) (Icc a b) := by
    simp only [hsum]
    exact (smooth_partial j hf).continuous.continuousOn.integrableOn_compact isCompact_Icc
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

end Input3PeriodicCubeFTC
