import ProjectionClosure776

-- KerReal step-5 row A2.Projection (census kerreal-census-773-86f8b8, PRINTS.txt:27-39).
-- Target: the closed Prop below with NO binders; its pp.fullNames print must equal the census literal of KWSequential713.Projection.
namespace KerRealStep5RowA2Projection776

theorem projection : KWSequential713.Projection := by
  intro P
  exact ⟨KerRealProjectionFibre776.core_map P, KerRealProjectionClosure776.extension P,
    KerRealProjectionClosure776.extension_realize P,
    KerRealProjectionClosure776.extension_core P⟩

end KerRealStep5RowA2Projection776
