import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace KerRealFiniteBoxMaximum1158

theorem second_nonpos {f : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f a)
    (hf : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ (deriv f) a) : deriv (deriv f) a ≤ 0 := by
  by_contra hn
  have hd : 0 < deriv (deriv f) a := lt_of_not_ge hn
  have hz : deriv f a = 0 := hm.deriv_eq_zero
  have hs : ∀ᶠ t in 𝓝[≠] a, 0 < slope (deriv f) a t :=
    (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).eventually (eventually_gt_nhds hd)
  rw [eventually_nhdsWithin_iff] at hs
  have hh : ∀ᶠ t in 𝓝 a,
      f t ≤ f a ∧ DifferentiableAt ℝ f t ∧ (t ≠ a → 0 < slope (deriv f) a t) := by
    filter_upwards [hm, hf, hs] with t ht hft hst
    exact ⟨ht, hft, by simpa using hst⟩
  obtain ⟨l, r, ⟨hla, har⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  let b := (a + r) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbr : b < r := by dsimp [b]; linarith
  have hall : ∀ t ∈ Icc a b,
      f t ≤ f a ∧ DifferentiableAt ℝ f t ∧ (t ≠ a → 0 < slope (deriv f) a t) := by
    intro t ht
    exact hlr ⟨lt_of_lt_of_le hla ht.1, lt_of_le_of_lt ht.2 hbr⟩
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (fun t ht => (hall t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hall t ⟨ht.1.le, ht.2.le⟩).2.1.hasDerivAt)
  have hp := (hall c ⟨hc.1.le, hc.2.le⟩).2.2 (ne_of_gt hc.1)
  rw [slope_def_field, hz, sub_zero] at hp
  have hp' : 0 < deriv f c := by
    rcases div_pos_iff.mp hp with hh | hh
    · exact hh.1
    · linarith [hc.1]
  have hfb := (hall b ⟨hab.le, le_rfl⟩).1
  have he' : (f b - f a) / (b-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hfb) (sub_nonneg.mpr hab.le)
  rw [← he] at he'
  exact (not_lt_of_ge he') hp'

theorem slice_regular {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) f a) :
    (∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t) ∧ DifferentiableAt ℝ (deriv f) a := by
  constructor
  · exact (hf.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num)
  · have hh : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) a :=
      hf.fderiv_right (by norm_num)
    have hhh := hh.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    simpa [← deriv_fderiv] using hhh.differentiableAt (by norm_num)

abbrev Point := Fin 3 → ℝ
noncomputable def box (R Y : ℝ) : Set Point := {z |
  (-R ≤ z 0 ∧ z 0 ≤ R) ∧ (-R ≤ z 1 ∧ z 1 ≤ R) ∧ (0 ≤ z 2 ∧ z 2 ≤ Y)}
noncomputable def inside (R Y : ℝ) : Set Point := {z |
  (-R < z 0 ∧ z 0 < R) ∧ (-R < z 1 ∧ z 1 < R) ∧ (0 < z 2 ∧ z 2 < Y)}
noncomputable def quad (z : Point) : ℝ := ∑ j, (z j)^2

theorem inside_open (R Y : ℝ) : IsOpen (inside R Y) := by
  exact ((isOpen_lt continuous_const (continuous_apply 0)).and
    (isOpen_lt (continuous_apply 0) continuous_const)).and
    (((isOpen_lt continuous_const (continuous_apply 1)).and
    (isOpen_lt (continuous_apply 1) continuous_const)).and
    ((isOpen_lt continuous_const (continuous_apply 2)).and
    (isOpen_lt (continuous_apply 2) continuous_const)))

theorem inside_sub_box (R Y : ℝ) : inside R Y ⊆ box R Y := by
  rintro z ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  exact ⟨⟨a.le,b.le⟩,⟨c.le,d.le⟩,⟨e.le,f.le⟩⟩

theorem box_compact (R Y : ℝ) : IsCompact (box R Y) := by
  have he : box R Y = Icc (![(-R),(-R),0] : Point) ![R,R,Y] := by
    ext z
    simp only [box, mem_setOf_eq, mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
      constructor <;> intro i <;> fin_cases i <;> simp_all
    · rintro ⟨a,b⟩
      exact ⟨⟨a 0,b 0⟩,⟨a 1,b 1⟩,⟨a 2,b 2⟩⟩
  rw [he]
  exact isCompact_Icc

theorem quad_slice (z : Point) (j : Fin 3) (t : ℝ) :
    quad (Function.update z j t) = t^2 + (quad z - (z j)^2) := by
  fin_cases j <;> simp [quad, Fin.sum_univ_three, Function.update] <;> ring

theorem quad_contDiff : ContDiff ℝ (2 : WithTop ℕ∞) quad := by
  unfold quad
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2

theorem second_add {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) f a)
    (hg : ContDiffAt ℝ (2 : WithTop ℕ∞) g a) :
    deriv (deriv (fun t => f t + g t)) a = deriv (deriv f) a + deriv (deriv g) a := by
  obtain ⟨hf1,hf2⟩ := slice_regular hf
  obtain ⟨hg1,hg2⟩ := slice_regular hg
  have he : deriv (fun t => f t + g t) =ᶠ[𝓝 a] (fun t => deriv f t + deriv g t) := by
    filter_upwards [hf1,hg1] with t ht hu
    exact deriv_add ht hu
  exact ((hf2.hasDerivAt.add hg2.hasDerivAt).congr_of_eventuallyEq he).deriv

theorem second_quad (ε c a : ℝ) :
    deriv (deriv (fun t : ℝ => ε * (t^2+c))) a = 2*ε := by
  have hg (t : ℝ) : HasDerivAt (fun t : ℝ => ε*(t^2+c)) (ε*(2*t)) t := by
    convert (((hasDerivAt_id t).pow 2).add_const c).const_mul ε using 1 <;> dsimp <;> ring
  have he : deriv (fun t : ℝ => ε*(t^2+c)) = fun t => ε*(2*t) :=
    funext fun t => (hg t).deriv
  rw [he]
  convert (((hasDerivAt_id a).const_mul 2).const_mul ε).deriv using 1 <;> ring

theorem laplacian_perturb (w : Point → ℝ) (z : Point) (ε : ℝ)
    (hw : ContDiffAt ℝ (2 : WithTop ℕ∞) w z) :
    (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      (w (Function.update z j t) + ε * quad (Function.update z j t)))) (z j)) =
    (∑ j : Fin 3, deriv (deriv (fun t : ℝ => w (Function.update z j t))) (z j)) + 6*ε := by
  have hj (j : Fin 3) :
      deriv (deriv (fun t : ℝ => w (Function.update z j t) + ε*quad (Function.update z j t))) (z j) =
      deriv (deriv (fun t : ℝ => w (Function.update z j t))) (z j) + 2*ε := by
    have hu := (contDiff_update (𝕜 := ℝ) (2 : WithTop ℕ∞) z j).contDiffAt (x := z j)
    have hws : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun t => w (Function.update z j t)) (z j) := by
      have hw' : ContDiffAt ℝ (2 : WithTop ℕ∞) w (Function.update z j (z j)) := by simpa using hw
      exact hw'.comp (z j) hu
    have hqs : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun t => ε*quad (Function.update z j t)) (z j) :=
      contDiffAt_const.mul (quad_contDiff.contDiffAt.comp (z j) hu)
    rw [second_add hws hqs]
    simp_rw [quad_slice]
    rw [second_quad]
  simp_rw [hj]
  simp [Fin.sum_univ_three]
  ring

theorem finite_box_maximum
    (R Y : ℝ) (hR : 0 < R) (hY : 0 < Y)
    (w : (Fin 3 → ℝ) → ℝ) :
    let B : Set (Fin 3 → ℝ) := {z |
      (-R ≤ z 0 ∧ z 0 ≤ R) ∧ (-R ≤ z 1 ∧ z 1 ≤ R) ∧ (0 ≤ z 2 ∧ z 2 ≤ Y)}
    let O : Set (Fin 3 → ℝ) := {z |
      (-R < z 0 ∧ z 0 < R) ∧ (-R < z 1 ∧ z 1 < R) ∧ (0 < z 2 ∧ z 2 < Y)}
    ContinuousOn w B →
    ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) w O →
    (∀ z ∈ O, 0 ≤ ∑ j : Fin 3,
      deriv (deriv (fun t : ℝ => w (Function.update z j t))) (z j)) →
    (∀ z ∈ B, z ∉ O → w z ≤ 0) →
    ∀ z ∈ B, w z ≤ 0 := by
  change ContinuousOn w (box R Y) → ContDiffOn ℝ (2 : WithTop ℕ∞) w (inside R Y) →
    (∀ z ∈ inside R Y, 0 ≤ ∑ j : Fin 3,
      deriv (deriv (fun t : ℝ => w (Function.update z j t))) (z j)) →
    (∀ z ∈ box R Y, z ∉ inside R Y → w z ≤ 0) → ∀ z ∈ box R Y, w z ≤ 0
  intro hc hd hl hb z hz
  have hquad (p : Point) (hp : p ∈ box R Y) : quad p ≤ 2*R^2+Y^2 := by
    rcases hp with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
    have h0 : (p 0)^2 ≤ R^2 := by nlinarith
    have h1 : (p 1)^2 ≤ R^2 := by nlinarith
    have h2 : (p 2)^2 ≤ Y^2 := by nlinarith
    simp only [quad, Fin.sum_univ_three]
    linarith
  have hbound (ε : ℝ) (hε : 0 < ε) : w z ≤ ε*(2*R^2+Y^2) := by
    let v : Point → ℝ := fun p => w p + ε*quad p
    have hvc : ContinuousOn v (box R Y) := hc.add
      (continuous_const.mul quad_contDiff.continuous).continuousOn
    obtain ⟨p,hp,hm⟩ := (box_compact R Y).exists_isMaxOn ⟨z,hz⟩ hvc
    have hn : p ∉ inside R Y := by
      intro hpo
      have ho : inside R Y ∈ 𝓝 p := (inside_open R Y).mem_nhds hpo
      have hwp : ContDiffAt ℝ (2 : WithTop ℕ∞) w p := hd.contDiffAt ho
      have hvp : ContDiffAt ℝ (2 : WithTop ℕ∞) v p := hwp.add
        (contDiffAt_const.mul quad_contDiff.contDiffAt)
      have hm' : IsLocalMax v p := hm.isLocalMax (mem_of_superset ho (inside_sub_box R Y))
      have hnon : (∑ j : Fin 3,
          deriv (deriv (fun t : ℝ => v (Function.update p j t))) (p j)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        have hu := (contDiff_update (𝕜 := ℝ) (2 : WithTop ℕ∞) p j).contDiffAt (x := p j)
        have hs : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun t => v (Function.update p j t)) (p j) := by
          have hvp' : ContDiffAt ℝ (2 : WithTop ℕ∞) v (Function.update p j (p j)) := by simpa using hvp
          exact hvp'.comp (p j) hu
        have hm'' : IsLocalMax v (Function.update p j (p j)) := by simpa using hm'
        have hsm : IsLocalMax (fun t => v (Function.update p j t)) (p j) :=
          hm''.comp_continuous hu.continuousAt
        exact second_nonpos hsm (slice_regular hs).1 (slice_regular hs).2
      have he := laplacian_perturb w p ε hwp
      change (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        w (Function.update p j t) + ε*quad (Function.update p j t))) (p j)) ≤ 0 at hnon
      rw [he] at hnon
      have := hl p hpo
      linarith
    have hqnon : 0 ≤ quad z := Finset.sum_nonneg fun j _ => sq_nonneg (z j)
    have hmz : v z ≤ v p := hm hz
    have hbp := hb p hp hn
    have hqp := mul_le_mul_of_nonneg_left (hquad p hp) hε.le
    dsimp [v] at hmz
    nlinarith
  have hC : 0 < 2*R^2+Y^2 := by nlinarith [sq_pos_of_pos hR, sq_nonneg Y]
  by_contra hn
  have hwz : 0 < w z := lt_of_not_ge hn
  have he : 0 < w z / (2*(2*R^2+Y^2)) := div_pos hwz (by linarith)
  have hh := hbound (w z / (2*(2*R^2+Y^2))) he
  have heq : w z / (2*(2*R^2+Y^2)) * (2*R^2+Y^2) = w z / 2 := by
    field_simp [ne_of_gt hC]
    <;> ring
  rw [heq] at hh
  linarith

end KerRealFiniteBoxMaximum1158
