import Input3PairedEmbedding
import Input3PairedCharacters

open KWTargetPerturbation Input3PhysicalKernel Input3SourceHeight Input3SourceModes
open Input3SeparatedKernel Input3SourceInverse CubeOrthogonality1160 MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PairedImage

theorem origin_Q {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) : pt 0 s ∈ KWMW268.Q0box 0 := by
  refine ⟨fun j => ?_,(pt_height _ _) ▸ hs⟩
  norm_num [KWMW268.a,pt,Fin.snoc_castSucc]

theorem quarter (n : Lattice) (hn : n ≠ 0) : ∃ z : Tangent,
    (∀ s ∈ Ioo (0:ℝ) 4, pt z s ∈ KWMW268.Q0box 0) ∧ phase 3 n z = Complex.I := by
  obtain ⟨j,hj⟩ := Function.ne_iff.1 hn
  have hm : (1 : ℝ) ≤ |(n j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hj
  have hn0 : (n j : ℝ) ≠ 0 := by exact_mod_cast hj
  let t := 3 / (2 * (n j : ℝ))
  let z : Tangent := Pi.single j t
  have ht : |t| < 3 := by
    dsimp [t]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨z,fun s hs => ⟨fun l => ?_,(pt_height _ _) ▸ hs⟩,?_⟩
  · simp only [z,pt,Fin.snoc_castSucc,KWMW268.a,Nat.cast_zero,zero_add]
    by_cases h : l = j
    · subst l; simpa using abs_lt.mp ht
    · simp [Pi.single_eq_of_ne h]
  · rw [phase_trig n z 0]
    have hp : MWLitSpModeContract784.phase n (pt z 0) = Real.pi / 2 := by
      simp only [MWLitSpModeContract784.phase,pt,Fin.snoc_castSucc,z]
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl,mul_zero])
        (fun h => absurd (Finset.mem_univ j) h),Pi.single_eq_same]
      dsimp [t,MWLitSpModeContract784.xi]
      field_simp
      ring
    simp [hp]

theorem sample (n : Lattice) (z : Tangent) (hz : phase 3 n z = Complex.I)
    (H : Point → KWFmu370.St) (v : ℝ → V) (s : ℝ) (k : Fin 24)
    (h0 : coord k (H (pt 0 s)) = ((phase 3 n 0 * v s k).re : ℂ))
    (h1 : coord k (H (pt z s)) = ((phase 3 n z * v s k).re : ℂ)) :
    v s k = coord k (H (pt 0 s)) - Complex.I * coord k (H (pt z s)) := by
  rw [h0,h1,hz]
  have e : phase 3 n 0 = 1 := by simp [phase]
  rw [e,one_mul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem profile_data (n : Lattice) (hn : n ≠ 0) (H : Point → KWFmu370.St) (v : ℝ → V)
    (h : ∀ s ∈ Ioo (0:ℝ) 4, ∀ x, pt x s ∈ KWMW268.Q0box 0 → ∀ k, coord k (H (pt x s)) = ((phase 3 n x * v s k).re : ℂ)) :
    (ContinuousOn H KWMW272.Slab → AEStronglyMeasurable v (volume.restrict (Ioo (0:ℝ) 4))) ∧
    ((∃ C : ℝ, ∀ p ∈ KWMW268.Q0box 0, ‖H p‖ ≤ C) →
      ∃ D : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖v s‖ ≤ D) := by
  obtain ⟨z,hz,hI⟩ := quarter n hn
  have he (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 4) (k : Fin 24) :=
    sample n z hI H v s k (h s hs 0 (origin_Q hs) k) (h s hs z (hz s hs) k)
  constructor
  · intro hc
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    apply continuousOn_pi.mpr
    intro k
    have hcomp (x : Tangent) : ContinuousOn (fun s => coord k (H (pt x s))) (Ioo (0:ℝ) 4) :=
      (coord k).continuous.comp_continuousOn (hc.comp
        ((Input3SourceBand.continuous_pt.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
        (fun s hs => (pt_slab x s).2 hs))
    exact ((hcomp 0).sub (continuousOn_const.mul (hcomp z))).congr fun s hs => he s hs k
  · rintro ⟨C,hC⟩
    let B := ∑ k : Fin 24, ‖coord k‖
    have hB (k : Fin 24) : ‖coord k‖ ≤ B :=
      Finset.single_le_sum (fun l _ => norm_nonneg (coord l)) (Finset.mem_univ k)
    have h0 : 0 ≤ B := (norm_nonneg (coord 0)).trans (hB 0)
    let D := B * max C 0
    have nn : 0 ≤ D := mul_nonneg h0 (le_max_right ..)
    have bound (p : Point) (hp : p ∈ KWMW268.Q0box 0) (k : Fin 24) : ‖coord k (H p)‖ ≤ D :=
      ((coord k).le_opNorm _).trans (mul_le_mul (hB k) ((hC p hp).trans (le_max_left ..))
        (norm_nonneg _) h0)
    refine ⟨D+D,fun s hs => (pi_norm_le_iff_of_nonneg (add_nonneg nn nn)).mpr (fun k => ?_)⟩
    rw [he s hs k]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul]
    exact add_le_add (bound _ (origin_Q hs) k) (bound _ (hz s hs) k)

end Input3PairedImage
