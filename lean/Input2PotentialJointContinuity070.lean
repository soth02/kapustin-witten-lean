import Input2ZeroJetPotentialContinuity070
set_option autoImplicit false
namespace Input2PotentialJointContinuity070
open KWSeamm280 KWSzaHtail258
open scoped Topology

theorem potential_continuousOn (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) :
    ContinuousOn
      (fun p : X3 × CValue => KWPairConsumer330.potential d p.1 p.2)
      {p : X3 × CValue | 0 < p.1 2} := by
  have he : Continuous (fun y : X3 => eT.symm (0,y)) := by
    have heq : (fun y : X3 => eT.symm (0,y)) =
        (fun y : X3 => ![(0 : ℝ), y 0, y 1, y 2]) := by
      funext y i
      fin_cases i <;> rfl
    rw [heq]
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  intro p hp
  have hsp : eT.symm (0,p.1) ∈ KWTargetPerturbation.halfSpace := hp
  have hslice : ContinuousAt (fun q : X3 × CValue => eT.symm (0,q.1)) p :=
    (he.comp continuous_fst).continuousAt
  have hA := (KWHx637.connection_continuousAt d hs _ hsp).comp
    (f := fun q : X3 × CValue => eT.symm (0,q.1)) hslice
  have hP := (KWTargetFermiCoefficientRegularity.staticHiggs_c1_at d hs _ hsp).continuousAt.comp
    (f := fun q : X3 × CValue => eT.symm (0,q.1)) hslice
  let tuple : X3 × CValue →
      (KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields) × CValue := fun q =>
    (((KWA3StaticSlices.staticSliceBackground d).1 q.1,
      (KWA3StaticSlices.staticSliceBackground d).2 q.1), q.2)
  have ht : ContinuousAt tuple p :=
    (hA.prodMk hP).prodMk continuous_snd.continuousAt
  have hf := Input2ZeroJetPotentialContinuity070.continuous_zero_jet_formula.continuousAt.comp
    (f := tuple) ht
  dsimp only [tuple] at hf
  change ContinuousAt (fun q : X3 × CValue =>
    KWPairConsumer330.potential d q.1 q.2) p at hf
  exact hf.continuousWithinAt

end Input2PotentialJointContinuity070
