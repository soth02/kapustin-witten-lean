import TBox328
/-! Job 328: the v-free lattice cover.  Around any slab point `x₀` with `0 < α < x₀ 3 < β < 4`, the closures of the
sixteen lattice translates `TBox k α β (τ + sigma k s)` (`s : Fin 4 → Bool`, `τ` from the accepted `reduce`) cover an
open neighbourhood of `x₀`.  No object depends on `v`. -/
noncomputable section
open Set Filter Metric
open scoped Topology Classical

namespace KWG2328
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S KWG1305S KWG2318

/-- Corner shift: `2·a k` in the tangential coordinates selected by `s`, zero height. -/
def sigma (k : ℕ) (s : Fin 4 → Bool) : Point := fun i => if i = 3 then 0 else if s i then 2 * a k else 0

theorem sigma_lattice (k : ℕ) (s : Fin 4 → Bool) : IsLattice k (sigma k s) := by
  refine ⟨by simp [sigma], fun i hi => ?_⟩
  simp only [sigma, if_neg hi]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

theorem IsLattice.add {k : ℕ} {τ σ : Point} (h1 : IsLattice k τ) (h2 : IsLattice k σ) : IsLattice k (τ + σ) := by
  refine ⟨by simp [h1.1, h2.1], fun i hi => ?_⟩
  obtain ⟨n, hn⟩ := h1.2 i hi
  obtain ⟨m, hm⟩ := h2.2 i hi
  exact ⟨n + m, by simp only [Pi.add_apply, hn, hm, Int.cast_add]; ring⟩

/-- Open box with tangential window `(-3a, a)`: the union of the closed translates by `0` and `2a` contains it. -/
def BigBox (k : ℕ) (α β : ℝ) : Set Point :=
  Set.univ.pi (fun i : Fin 4 => if i = 3 then Ioo α β else Ioo (-(3 * a k)) (a k))

theorem BigBox_open (k : ℕ) (α β : ℝ) : IsOpen (BigBox k α β) := by
  unfold BigBox
  exact isOpen_set_pi finite_univ fun i _ => by split_ifs <;> exact isOpen_Ioo

/-- The v-free lattice cover lemma. -/
theorem lattice_cover (k : ℕ) {α β : ℝ} (hab : α < β) {x₀ : Point} (hα : α < x₀ 3) (hβ : x₀ 3 < β) :
    ∃ τ : Point, IsLattice k τ ∧ (⋃ s : Fin 4 → Bool, closure (TBox k α β (τ + sigma k s))) ∈ 𝓝 x₀ := by
  obtain ⟨τ, h3, hlat, hred⟩ := reduce k x₀
  refine ⟨τ, ⟨h3, hlat⟩, ?_⟩
  have ha := a_pos k
  have hN : IsOpen ((fun p : Point => p + τ) ⁻¹' BigBox k α β) :=
    (BigBox_open k α β).preimage (continuous_id.add continuous_const)
  have hx : x₀ ∈ (fun p : Point => p + τ) ⁻¹' BigBox k α β := by
    rw [mem_preimage, BigBox, mem_univ_pi]
    intro i
    by_cases hi : i = 3
    · subst hi; simp only [if_pos rfl, Pi.add_apply, h3, add_zero]; exact ⟨hα, hβ⟩
    · have := hred i hi; simp only [if_neg hi]; exact ⟨by linarith [this.1], this.2⟩
  refine mem_of_superset (hN.mem_nhds hx) fun p hp => ?_
  rw [mem_preimage, BigBox, mem_univ_pi] at hp
  rw [mem_iUnion]
  refine ⟨fun i => decide ((p + τ) i ≤ -a k), ?_⟩
  rw [closure_TBox, mem_preimage, mem_closure_Box hab]
  intro i
  have hpi := hp i
  by_cases hi : i = 3
  · subst hi
    have hpi' : α < p 3 + τ 3 ∧ p 3 + τ 3 < β := by simpa using hpi
    have e3 : (p + (τ + sigma k fun i => decide ((p + τ) i ≤ -a k))) 3 = p 3 + τ 3 := by simp [sigma]
    rw [if_pos rfl, e3]
    exact ⟨hpi'.1.le, hpi'.2.le⟩
  · have hpi' : -(3 * a k) < p i + τ i ∧ p i + τ i < a k := by simpa [hi] using hpi
    rw [if_neg hi]
    by_cases hle : p i + τ i ≤ -a k
    · have ei : (p + (τ + sigma k fun i => decide ((p + τ) i ≤ -a k))) i = p i + τ i + 2 * a k := by
        simp [sigma, hi, hle, add_assoc]
      rw [ei]
      exact ⟨by linarith [hpi'.1], by linarith⟩
    · have ei : (p + (τ + sigma k fun i => decide ((p + τ) i ≤ -a k))) i = p i + τ i := by
        simp [sigma, hi, hle]
      rw [ei]
      push_neg at hle
      exact ⟨hle.le, hpi'.2.le⟩

end KWG2328
