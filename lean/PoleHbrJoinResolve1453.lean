import PoleHbrJoin1453
import PoleData1448
import AllWindows1448

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace PoleHbrJoinResolve1453

/-- Post-acceptance instantiation (recorded in the frozen plan as outside this unit): the two
sibling hypotheses of `Input2PoleHbrJoin439.pole_hbr_join` are discharged by the accepted
`Input2PoleBranchData434.pole_branch_data` and `Input2HalfIntegerShell434.half_integer_branch_shell`.
Here `hd`, `hGc`, `hGK`, `hM` are consumed (they enter the main theorem only through hPBD). -/
theorem pole_hbr_join_resolved {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (k : ℤ) (E h : F →L[ℝ] F) (P : ℝ → Bool → (F →L[ℝ] F))
    (hP : ∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ (s : Bool) (x : F),
      P w s (E ((-(k : ℝ)) • x + h x)) =
        ((if s then (1 : ℝ) else -1) * (-(k : ℝ) + w)) • P w s x)
    {d K M : ℝ} (hd : 0 < d)
    (G : ℝ → F →L[ℝ] F) (hGc : ContinuousOn G (Ioc 0 d)) (hGK : ∀ r ∈ Ioc 0 d, ‖G r‖ ≤ K)
    (v : ℝ → F)
    (hv : ∀ r ∈ Ioc 0 d,
      HasDerivAt v ((1 / r) • E ((-(k : ℝ)) • v r + h (v r)) + G r (v r)) r)
    (hM : ∀ a ∈ Ioc 0 d, (∫ r in a..d, r * ‖v r‖ ^ 2) ≤ M) :
    ∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ s : Bool,
      Tendsto (fun η : ℝ => η⁻¹ * (∫ r in (η / 2)..η, ‖Real.sqrt r • P w s (v r)‖ ^ 2))
        (𝓝[>] 0) (𝓝 0) :=
  Input2PoleHbrJoin439.pole_hbr_join k E h P hP hd G hGc hGK v hv hM
    (fun M0 Q μ hQ hv' =>
      Input2PoleBranchData434.pole_branch_data M0 Q G μ hQ hd hGc hGK hv' hM)
    (fun m _ _ _ _ hG' hg hw he hM' =>
      Input2HalfIntegerShell434.half_integer_branch_shell m hd hG' hg hw he hM')

end PoleHbrJoinResolve1453
