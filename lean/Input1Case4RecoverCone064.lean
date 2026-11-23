import Input1Case4Recover064
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1Case4RecoverCone064

open Filter Topology

/-- The open source cone `{x | 0 < x 2}` is an open subset of `Space`. -/
theorem isOpen_cone : IsOpen {x : Space | 0 < x 2} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- The fibre vectors satisfying the two real w-equations form a closed subset of `V`. -/
theorem isClosed_weq :
    IsClosed {v : V | v ((4 : Fin 8), 0) = v ((5 : Fin 8), 1) ∧
      v ((4 : Fin 8), 1) = -v ((5 : Fin 8), 0)} :=
  (isClosed_eq (EuclideanSpace.proj ((4 : Fin 8), (0 : Fin 3))).continuous
      (EuclideanSpace.proj ((5 : Fin 8), (1 : Fin 3))).continuous).inter
    (isClosed_eq (EuclideanSpace.proj ((4 : Fin 8), (1 : Fin 3))).continuous
      (EuclideanSpace.proj ((5 : Fin 8), (0 : Fin 3))).continuous.neg)

/-- On the axis `x 0 = x 1 = 0`, the horizontal shift `x + s • sigma 0` has coordinates
`(s, 0, x 2)`. -/
theorem shift_coords (x : Space) (hx0 : x 0 = 0) (hx1 : x 1 = 0) (s : ℝ) :
    (x + s • sigma 0) 0 = s ∧ (x + s • sigma 0) 1 = 0 ∧ (x + s • sigma 0) 2 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sigma, EuclideanSpace.single_apply, hx0, hx1]

theorem w_eq_on_cone (psi : Space → V) (hcont : ContinuousOn psi {x : Space | 0 < x 2})
    (hh : ∀ x : Space, 0 < x 2 →
      (∑ j : Fin 3, (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) = 0) :
    ∀ x : Space, 0 < x 2 →
      psi x ((4 : Fin 8), 0) = psi x ((5 : Fin 8), 1) ∧ psi x ((4 : Fin 8), 1) = -psi x ((5 : Fin 8), 0) := by
  intro x hx
  by_cases hz : x 0 ^ 2 + x 1 ^ 2 ≠ 0
  · exact Input1Case4Recover064.w_eq_of_pairing_zero (psi x) x hx hz (hh x hx)
  · push_neg at hz
    have hx0 : x 0 = 0 := by
      have h : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hx1 : x 1 = 0 := by
      have h : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (pow_eq_zero_iff two_ne_zero).mp h
    obtain ⟨m, hm⟩ : ∃ m : ℝ → Space, m = fun s => x + s • sigma 0 := ⟨_, rfl⟩
    have hmc : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hc : Continuous m := by
        rw [hm]; exact continuous_const.add (continuous_id.smul continuous_const)
      have h0 : m 0 = x := by rw [hm]; simp
      have ht := hc.tendsto 0
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hpsi : ContinuousAt psi x := hcont.continuousAt (isOpen_cone.mem_nhds hx)
    have ht : Tendsto (fun s => psi (m s)) (𝓝[>] (0 : ℝ)) (𝓝 (psi x)) :=
      hpsi.tendsto.comp hmc
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), psi (m s) ∈ {v : V | v ((4 : Fin 8), 0) = v ((5 : Fin 8), 1) ∧
        v ((4 : Fin 8), 1) = -v ((5 : Fin 8), 0)} := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      obtain ⟨h0, h1, h2⟩ := shift_coords x hx0 hx1 s
      have hq : 0 < m s 2 := by simp only [hm]; rw [h2]; exact hx
      have hz' : m s 0 ^ 2 + m s 1 ^ 2 ≠ 0 := by
        simp only [hm]; rw [h0, h1]
        have hsq : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hsq, add_zero]
        exact ne_of_gt (pow_pos hs' 2)
      exact Input1Case4Recover064.w_eq_of_pairing_zero (psi (m s)) (m s) hq hz' (hh (m s) hq)
    exact isClosed_weq.mem_of_tendsto ht hev

end Input1Case4RecoverCone064
