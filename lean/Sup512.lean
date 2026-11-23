import Transfer512
import BarrierJoin467
set_option autoImplicit false
noncomputable section
namespace KWMollify512
open KWCoordinateLaplacian KWEJoin467

theorem coefficient_continuous : Continuous coefficient := by
  have hx : Continuous (fun p : Point => p.1) := continuous_fst
  have hy : Continuous (fun p : Point => p.2.1) := continuous_fst.comp continuous_snd
  have h := (((hx.sub (continuous_const (y := (4:ℝ)))).pow 2).add (hy.pow 2)).mul
    (((hx.add (continuous_const (y := (4:ℝ)))).pow 2).add (hy.pow 2))
  have he : coefficient = (fun p : Point =>
      ((p.1-4)^2+p.2.1^2)*((p.1+4)^2+p.2.1^2)) := funext coefficient_eq
  rw [he]
  exact h

theorem coefficient_nonnegative (x : Point) : 0 ≤ coefficient x := by
  rw [coefficient_eq]
  positivity

theorem coefficient_le_sup (K : Set Point) (hK : IsCompact K) (x : Point) (hx : x ∈ K) :
    |coefficient x| ≤ sSup (coefficient '' K) := by
  rw [abs_of_nonneg (coefficient_nonnegative x)]
  exact le_csSup (hK.bddAbove_image coefficient_continuous.continuousOn) ⟨x,hx,rfl⟩

theorem residual_transfer_sup (v w : Point → ℝ) (K : Set Point) (hK : IsCompact K)
    (eta B : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (hv : ∀ x ∈ K, |v x| ≤ B-1)
    (hw : ∀ x ∈ K, |w x-v x| ≤ eta)
    (hh : ∀ x ∈ K, ‖iteratedFDeriv ℝ 2 w x-iteratedFDeriv ℝ 2 v x‖ ≤ eta) :
    ∀ x ∈ K, |KWEJoin467.residual w x-KWEJoin467.residual v x| ≤
      (3+2*sSup (coefficient '' K)*Real.exp (2*B))*eta :=
  residual_transfer v w K eta B _ he he1 (coefficient_le_sup K hK) hv hw hh

end KWMollify512
