import PoleHbrJoin1453
import PoleBranchSum1441

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace PoleHbrJoinConsumer1453

/-- Consumer: the conclusion of `Input2PoleHbrJoin439.pole_hbr_join`, unchanged, is passed as the
`hbr` premise of the accepted `Input2PoleShell427.pole_shell_branch_sum` at the literal weight set
`W = {0, 1, -1, 2, -2, 3, -3}`.  The reconstruction `hsum` is the second clause of
`Input2PoleResidueInstance417.pole_residue_branches`; continuity of `v` is derived from the
r-equation.  hPBD and hHIS stay explicit, exactly as in the frozen statement. -/
theorem pole_shell_limit_of_join {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (k : ℤ) (E h : F →L[ℝ] F) (P : ℝ → Bool → (F →L[ℝ] F))
    (hP : ∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ (s : Bool) (x : F),
      P w s (E ((-(k : ℝ)) • x + h x)) =
        ((if s then (1 : ℝ) else -1) * (-(k : ℝ) + w)) • P w s x)
    (hsum : ∀ x : F,
      ∑ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), (P w true x + P w false x) = x)
    {d K M : ℝ} (hd : 0 < d)
    (G : ℝ → F →L[ℝ] F) (hGc : ContinuousOn G (Ioc 0 d)) (hGK : ∀ r ∈ Ioc 0 d, ‖G r‖ ≤ K)
    (v : ℝ → F)
    (hv : ∀ r ∈ Ioc 0 d,
      HasDerivAt v ((1 / r) • E ((-(k : ℝ)) • v r + h (v r)) + G r (v r)) r)
    (hM : ∀ a ∈ Ioc 0 d, (∫ r in a..d, r * ‖v r‖ ^ 2) ≤ M)
    (hPBD : ∀ (M0 Q : F →L[ℝ] F) (μ : ℝ), (∀ x : F, Q (M0 x) = μ • Q x) →
      (∀ r ∈ Ioc 0 d, HasDerivAt v ((1 / r) • M0 (v r) + G r (v r)) r) →
      (∀ s ∈ Ioc 0 d, HasDerivAt (fun r : ℝ => Real.sqrt r • Q (v r))
        (((μ + 1 / 2) / s) • (Real.sqrt s • Q (v s)) + Real.sqrt s • Q (G s (v s))) s) ∧
      ContinuousOn (fun r : ℝ => Real.sqrt r • Q (G r (v r))) (Ioc 0 d) ∧
      (∃ Gc : ℝ, 0 ≤ Gc ∧ ∀ a ∈ Ioc 0 d,
        (∫ s in a..d, ‖Real.sqrt s • Q (G s (v s))‖ ^ 2) ≤ Gc ^ 2) ∧
      (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖Real.sqrt s • Q (v s)‖ ^ 2) ≤ ‖Q‖ ^ 2 * M))
    (hHIS : ∀ (m : ℤ) (w g : ℝ → F) (G' M' : ℝ), 0 ≤ G' → ContinuousOn g (Ioc 0 d) →
      (∀ s ∈ Ioc 0 d, HasDerivAt w ((((m : ℝ) + 1 / 2) / s) • w s + g s) s) →
      (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G' ^ 2) →
      (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖w s‖ ^ 2) ≤ M') →
      Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (∫ r in (ε/2)..ε, r * ‖v r‖ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
  Input2PoleShell427.pole_shell_branch_sum P ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ) hsum v hd
    (fun r hr => (hv r hr).continuousAt.continuousWithinAt)
    (Input2PoleHbrJoin439.pole_hbr_join k E h P hP hd G hGc hGK v hv hM hPBD hHIS)

end PoleHbrJoinConsumer1453
