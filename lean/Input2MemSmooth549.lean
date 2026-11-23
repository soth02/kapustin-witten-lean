import Input2ParamSmooth543
import CirclePairing1416
import Input2CircleRotatedField464

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff

namespace Input2MemSmooth549

/-- The ambient rotation of the target statement (Input2CoreCircleInvariant471 form). -/
noncomputable abbrev rot (s : ℝ) (y : Euc3) : Euc3 :=
  (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (![Real.cos s * y 0 + Real.sin s * y 1, -Real.sin s * y 0 + Real.cos s * y 1, y 2] :
      Fin 3 → ℝ)

/-- The rotation fixes the third coordinate. -/
theorem rot_two (s : ℝ) (y : Euc3) : rot s y 2 = y 2 := rfl

/-- The rotation preserves the Euclidean norm. -/
theorem norm_rot (s : ℝ) (y : Euc3) : ‖rot s y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  show (Real.cos s * y 0 + Real.sin s * y 1) ^ 2 + (-Real.sin s * y 0 + Real.cos s * y 1) ^ 2
      + y 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq s

/-- Joint smoothness of the rotation in `(s, y)`. -/
theorem contDiff_rot : ContDiff ℝ ∞ (fun p : ℝ × Euc3 => rot p.1 p.2) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : ℝ × Euc3 => p.2 i) :=
    fun i => (((contDiff_piLp 2).mp contDiff_id) i).comp contDiff_snd
  have hcos : ContDiff ℝ ∞ (fun p : ℝ × Euc3 => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × Euc3 => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact (hcos.mul (hc 0)).add (hsin.mul (hc 1))
  · exact (hsin.neg.mul (hc 0)).add (hcos.mul (hc 1))
  · exact hc 2

/-- `CirclePairing1416.phase` is smooth in `s` (definition unfolded). -/
theorem contDiff_phase (k : ℤ) : ContDiff ℝ ∞ (CirclePairing1416.phase k) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (k : ℂ) * (s : ℂ) * Complex.I) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
  exact h.cexp

/-- Smoothness half. -/
theorem average_contDiff
    (W : ℝ → CValue →L[ℂ] CValue)
    (hWj : ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2))
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (k : ℤ) :
    ContDiff ℝ ∞ (fun y : Euc3 => ∫ s in (0 : ℝ)..(2 * Real.pi),
      CirclePairing1416.phase (-k) s • W s (f (rot s y))) := by
  have hW : ContDiff ℝ ∞ (fun p : ℝ × Euc3 => W p.1 (f (rot p.1 p.2))) :=
    hWj.comp (contDiff_fst.prodMk (hf.comp contDiff_rot))
  have hph : ContDiff ℝ ∞ (fun p : ℝ × Euc3 => CirclePairing1416.phase (-k) p.1) :=
    (contDiff_phase (-k)).comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun p : ℝ × Euc3 =>
      CirclePairing1416.phase (-k) p.1 • W p.1 (f (rot p.1 p.2))) :=
    ((contDiff_smul (𝕜 := ℂ) (F := CValue) (n := ∞)).restrict_scalars ℝ).comp
      (hph.prodMk hW)
  exact Input2ParamSmooth543.contDiff_intervalIntegral_param _ hg 0 (2 * Real.pi)

/-- Support half: a nonzero average at `n` forces some rotated point of `n` into the
support of `f`; the rotation fixes the third coordinate. -/
theorem average_ne_zero_exists
    (W : ℝ → CValue →L[ℂ] CValue) (f : Euc3 → CValue) (k : ℤ) (y : Euc3)
    (hy : (∫ s in (0 : ℝ)..(2 * Real.pi),
      CirclePairing1416.phase (-k) s • W s (f (rot s y))) ≠ 0) :
    ∃ s : ℝ, f (rot s y) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hy
  have h0 : (fun s : ℝ => CirclePairing1416.phase (-k) s • W s (f (rot s y))) =
      fun _ => (0 : CValue) := by
    funext s
    rw [h s, map_zero, smul_zero]
  rw [h0, intervalIntegral.integral_zero]

theorem polefree_average_smooth
    (W : ℝ → CValue →L[ℂ] CValue)
    (hWj : ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2))
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1})
    (k : ℤ) (F : Euc3 → CValue)
    (hF : ∀ y : Euc3, F y = ∫ s in (0 : ℝ)..(2 * Real.pi),
      CirclePairing1416.phase (-k) s • W s (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.cos s * y 0 + Real.sin s * y 1, -Real.sin s * y 0 + Real.cos s * y 1, y 2] :
          Fin 3 → ℝ)))) :
    ContDiff ℝ ∞ F ∧
      tsupport (fun n : Sphere3 => F (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1} := by
  have hFe : F = fun y : Euc3 => ∫ s in (0 : ℝ)..(2 * Real.pi),
      CirclePairing1416.phase (-k) s • W s (f (rot s y)) := funext hF
  refine ⟨hFe ▸ average_contDiff W hWj f hf k, ?_⟩
  -- support: the third coordinates of `K := tsupport` form a compact `T ⊆ (0,1)`
  set K := tsupport (fun n : Sphere3 => f (n : Euc3)) with hKdef
  have hKc : IsCompact K := (isClosed_tsupport _).isCompact
  have h2 : ContDiff ℝ ∞ (fun y : Euc3 => y (2 : Fin 3)) :=
    ((contDiff_piLp 2).mp contDiff_id) (2 : Fin 3)
  have hpc : Continuous (fun n : Sphere3 => (n : Euc3) (2 : Fin 3)) :=
    h2.continuous.comp continuous_subtype_val
  set T := (fun n : Sphere3 => (n : Euc3) (2 : Fin 3)) '' K with hTdef
  have hTcl : IsClosed T := (hKc.image hpc).isClosed
  have hsupp : Function.support (fun n : Sphere3 => F (n : Euc3)) ⊆
      (fun n : Sphere3 => (n : Euc3) (2 : Fin 3)) ⁻¹' T := by
    intro n hn
    rw [Function.mem_support, hFe] at hn
    obtain ⟨s, hs⟩ := average_ne_zero_exists W f k (n : Euc3) hn
    have hmem : rot s (n : Euc3) ∈ Sphere3 := by
      rw [mem_sphere_zero_iff_norm, norm_rot]
      exact mem_sphere_zero_iff_norm.mp n.2
    let m : Sphere3 := ⟨rot s (n : Euc3), hmem⟩
    have hmK : m ∈ K := subset_tsupport _ (Function.mem_support.mpr hs)
    exact ⟨m, hmK, rot_two s (n : Euc3)⟩
  intro n hn
  have hnT : (n : Euc3) (2 : Fin 3) ∈ T :=
    closure_minimal hsupp (hTcl.preimage hpc) hn
  obtain ⟨m, hmK, hm2⟩ := hnT
  have hb := hKf hmK
  simp only [Set.mem_setOf_eq] at hb ⊢
  rw [← hm2]
  exact hb

end Input2MemSmooth549
