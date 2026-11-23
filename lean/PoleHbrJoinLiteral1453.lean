import PoleResidueInstance1445
import PoleHbrJoinConsumer1453
import PoleHbrJoinResolve1453

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace PoleHbrJoinLiteral1453

/-- Literal-instance consumer.  The accepted `Input2PoleResidueInstance417.pole_residue_branches`
at its real parameter `(k : ℝ)` for a circle type `k : ℤ` supplies E, h, P, the first P-clause
(passed by plain application as `hP` of `pole_hbr_join`) and the reconstruction.  For every
r-equation profile with bounded continuous remainder and weighted energy, every branch has the
hbr limit and the weighted pole shell limit follows.  The profile hypotheses hv, hM, hGc, hGK
remain explicit; no physical profile is constructed here. -/
theorem literal_branch_limits
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (k : ℤ) :
    ∃ E h : CValue →L[ℝ] CValue,
      (∀ z : CValue, E z = Complex.I •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)) ∧
      (∀ z : CValue, h z = -(Complex.I • gc z)) ∧
      ∃ P : ℝ → Bool → (CValue →L[ℝ] CValue),
        ∀ (d K M : ℝ), 0 < d → ∀ (G : ℝ → CValue →L[ℝ] CValue), ContinuousOn G (Ioc 0 d) →
          (∀ r ∈ Ioc 0 d, ‖G r‖ ≤ K) → ∀ (v : ℝ → CValue),
          (∀ r ∈ Ioc 0 d,
            HasDerivAt v ((1 / r) • E ((-(k : ℝ)) • v r + h (v r)) + G r (v r)) r) →
          (∀ a ∈ Ioc 0 d, (∫ r in a..d, r * ‖v r‖ ^ 2) ≤ M) →
          (∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ s : Bool,
            Tendsto (fun η : ℝ => η⁻¹ * (∫ r in (η / 2)..η, ‖Real.sqrt r • P w s (v r)‖ ^ 2))
              (𝓝[>] 0) (𝓝 0)) ∧
          Tendsto (fun ε : ℝ => ε⁻¹ * (∫ r in (ε/2)..ε, r * ‖v r‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨E, h, hE, hh, P, hP, hsum⟩ :=
    Input2PoleResidueInstance417.pole_residue_branches D' hD' Ag hAg gc hgc (k : ℝ)
  refine ⟨E, h, hE, hh, P, ?_⟩
  intro d K M hd G hGc hGK v hv hM
  have hbr := PoleHbrJoinResolve1453.pole_hbr_join_resolved k E h P hP hd G hGc hGK v hv hM
  exact ⟨hbr, Input2PoleShell427.pole_shell_branch_sum P ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ)
    hsum v hd (fun r hr => (hv r hr).continuousAt.continuousWithinAt) hbr⟩

end PoleHbrJoinLiteral1453
