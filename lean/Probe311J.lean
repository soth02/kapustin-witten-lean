import C1304
import Consumer161
import Consumer164J
import Difference167J
import Main715J
import KWPoissonMassOne293
import S2Bound311
set_option autoImplicit false
set_option pp.proofs false
set_option pp.fullNames true
open KWTargetApproximation KWCoordinateLaplacian KWEnergyStepC3AK083N361

#print KWEnergyStepC3F012Drop420.F405
#check PoissonC1304.exists_C1
#check KWF405S2Bound150.same_witness
#check KWDifference167.euclidean_c2
#check KWDifference167.c3_sign_literal
#check KWS3Flat164.c3_flat
#check OpenGradient161.c2_contract
#check KWPoissonMassOne293.weak_compare
#check KWS10Reexport715.P_knot_from_685
#check KWIdent482.coords_vec
#check KWIdent482.vec_coords
#print KWF405Model150.m
#print KWF405S2Bound150.m
#print KWNamed454.vec
#print KWIdent482.coords

namespace KWF405Join311Probe
theorem model_identity (d : Data) (j : Fin 2) (q : Point) :
    KWF405S2Bound150.m d j q = KWF405Model150.m d j q := rfl

theorem both_centers (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin 2, ∃ h : PoissonC161.E → ℝ,
      PoissonC161.C1 d.a (KWNamed454.vec (center d j,0,0))
        (KWEnergyStepC3F012Drop420.Mp M) h := by
  obtain ⟨M,hM,_,_⟩ := KWF405S2Bound150.same_witness d hd hs.2.2.1
  refine ⟨M,hM,fun j => ?_⟩
  exact PoissonC1304.exists_C1 _ _ _ hd.1
    (by simp [KWNamed454.vec]) (KWEnergyStepC3F012Drop420.Mp_pos hM).le
end KWF405Join311Probe
