import GmOffDiagSym159
import Mathlib.Analysis.Matrix
import Mathlib.Topology.Instances.Matrix
open GmOffDiagSym159
set_option autoImplicit false
namespace GmMatrixTopology257
theorem linfty_topology_eq257 :
    @UniformSpace.toTopologicalSpace M24
      (@PseudoMetricSpace.toUniformSpace M24
        (@SeminormedAddCommGroup.toPseudoMetricSpace M24
          (@NormedAddCommGroup.toSeminormedAddCommGroup M24
            Matrix.linftyOpNormedAddCommGroup))) =
      (inferInstance : TopologicalSpace M24) := by
  rfl
theorem continuousOn_linfty_of_matrix257 {X : Type*} [TopologicalSpace X]
    (f : X → M24) (S : Set X) (hf : ContinuousOn f S) :
    @ContinuousOn X M24 _
      (@UniformSpace.toTopologicalSpace M24
        (@PseudoMetricSpace.toUniformSpace M24
          (@SeminormedAddCommGroup.toPseudoMetricSpace M24
            (@NormedAddCommGroup.toSeminormedAddCommGroup M24
              Matrix.linftyOpNormedAddCommGroup)))) f S := by
  simpa only [linfty_topology_eq257] using hf
theorem continuousOn_matrix_of_linfty257 {X : Type*} [TopologicalSpace X]
    (f : X → M24) (S : Set X)
    (hf : @ContinuousOn X M24 _
      (@UniformSpace.toTopologicalSpace M24
        (@PseudoMetricSpace.toUniformSpace M24
          (@SeminormedAddCommGroup.toPseudoMetricSpace M24
            (@NormedAddCommGroup.toSeminormedAddCommGroup M24
              Matrix.linftyOpNormedAddCommGroup)))) f S) :
    ContinuousOn f S := by
  simpa only [linfty_topology_eq257] using hf
end GmMatrixTopology257
