import KerRealCubicalShellPartition955
import KerRealNewtonianTestIntegrability944

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealCubicalShellPartition955Consumer

/-- Final conjunct of `cubical_shell_partition` at the literal Newtonian-Laplacian integrand;
shell integrability comes from accepted944's global integrability, restricted to the shell. -/
theorem newtonian_laplacian_shell_partition
    (phi : KerRealE1SymbolBridge924.Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (R eps : ℝ) (heps : 0 < eps) (hepsR : eps < R) :
    (∀ a ∈ KerRealCubicalShellPartition955.indices,
      IntegrableOn (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.newtonian q *
          KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
        (KerRealCubicalShellPartition955.closedBox R eps a)
        (volume : Measure KerRealE1SymbolBridge924.Z)) ∧
    (∫ q in KerRealCubicalShellPartition955.shell R eps,
        KerRealPuncturedKernel933.newtonian q *
          KerRealNewtonianTestIntegrability944.scalarLaplacian phi q
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) =
      ∑ a ∈ KerRealCubicalShellPartition955.indices,
        ∫ q in KerRealCubicalShellPartition955.closedBox R eps a,
          KerRealPuncturedKernel933.newtonian q *
            KerRealNewtonianTestIntegrability944.scalarLaplacian phi q
          ∂(volume : Measure KerRealE1SymbolBridge924.Z) :=
  (KerRealCubicalShellPartition955.cubical_shell_partition R eps heps hepsR).2.2.2.2 _
    (KerRealNewtonianTestIntegrability944.newtonian_laplacian_test_integrable
      phi hphi hc).integrableOn

/-- The same statement with `scalarLaplacian` spelled out as accepted944's positive
coordinate sum of literal update-line derivatives. -/
theorem newtonian_laplacian_shell_partition_expanded
    (phi : KerRealE1SymbolBridge924.Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) (R eps : ℝ) (heps : 0 < eps) (hepsR : eps < R) :
    (∀ a ∈ KerRealCubicalShellPartition955.indices,
      IntegrableOn (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.newtonian q *
          ∑ j : Fin 3, KerRealE1SymbolBridge924.coordDeriv
            (fun p => KerRealE1SymbolBridge924.coordDeriv phi p j) q j)
        (KerRealCubicalShellPartition955.closedBox R eps a)
        (volume : Measure KerRealE1SymbolBridge924.Z)) ∧
    (∫ q in KerRealCubicalShellPartition955.shell R eps,
        KerRealPuncturedKernel933.newtonian q *
          ∑ j : Fin 3, KerRealE1SymbolBridge924.coordDeriv
            (fun p => KerRealE1SymbolBridge924.coordDeriv phi p j) q j
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) =
      ∑ a ∈ KerRealCubicalShellPartition955.indices,
        ∫ q in KerRealCubicalShellPartition955.closedBox R eps a,
          KerRealPuncturedKernel933.newtonian q *
            ∑ j : Fin 3, KerRealE1SymbolBridge924.coordDeriv
              (fun p => KerRealE1SymbolBridge924.coordDeriv phi p j) q j
          ∂(volume : Measure KerRealE1SymbolBridge924.Z) :=
  newtonian_laplacian_shell_partition phi hphi hc R eps heps hepsR

end KerRealCubicalShellPartition955Consumer
