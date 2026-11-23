import Input3WindowPairs
open Set Filter Input3AllPeriodSeparation
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ContinuousWindow

private theorem eliminate_error {A : ℕ→Space→ℝ} {e : ℕ→ℝ} {C D : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O, A t r≤C+e t)
    (transfer : ∀ B, (∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O, A t r≤B) → D≤B) : D≤C := by
  obtain ⟨O,hO,H⟩ := h
  apply le_of_forall_pos_le_add
  intro ε hε
  apply transfer (C+ε)
  refine ⟨O,hO,?_⟩
  filter_upwards [H,he.eventually_lt_const hε] with t ht he'
  exact fun r hr => (ht r hr).trans (add_le_add_left he'.le _)

theorem value_bound_error (f : Space→ℂ) (hf : Continuous f) (hp : ∀ x j, f (x+Pi.single j 6)=f x)
    (x : Space) {C : ℝ} {e : ℕ→ℝ} (he : Tendsto e atTop (𝓝 0))
    (hB : ∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O, ‖smoothReadout t f (r+x)‖≤C+e t) :
    ‖f x‖≤C := eliminate_error he hB (fun _ => value_bound f hf hp x)

theorem pair_bound_error (f g : Space→ℂ) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x j, f (x+Pi.single j 6)=f x) (hq : ∀ x j, g (x+Pi.single j 6)=g x)
    (x y : Space) {C : ℝ} {e : ℕ→ℝ} (he : Tendsto e atTop (𝓝 0))
    (hB : ∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O,
      ‖smoothReadout t f (r+x)-smoothReadout t g (r+y)‖≤C+e t) :
    ‖f x-g y‖≤C := eliminate_error he hB (fun _ => pair_bound f g hf hg hp hq x y)

end Input3ContinuousWindow
