import Install371

noncomputable section
set_option autoImplicit false
namespace KWLiteralNorm374

/-- Definitional transport of the accepted named-type norm to its literal carrier. -/
noncomputable instance instNormLiteral :
    Norm {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q} :=
  KWXNorm371.instNormXprime371

/-- This is the accepted structure itself, with no new norm-law proof. -/
noncomputable instance instNormedAddCommGroupLiteral :
    NormedAddCommGroup {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q} :=
  KWXNorm371.instNormedAddCommGroupXprime371

noncomputable instance instNormedSpaceLiteral :
    NormedSpace ℝ {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q} :=
  KWXNorm371.instNormedSpaceXprime371

end KWLiteralNorm374
