import ScalarBoxBackground

noncomputable section
open Set KWCoordinateLaplacian KWCompactScalarComparison KWQuadraticPerturbation
open KWRLap453
namespace KWBoxLinear

/-- Classical maximum principle with a nonnegative potential, including its zero set. -/
theorem maximum {K : Set Point} (hK : IsCompact K) (V u v : Point → ℝ)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    (h2u : ContDiffOn ℝ 2 u (interior K)) (h2v : ContDiffOn ℝ 2 v (interior K))
    (hboundary : ∀ p ∈ K \ interior K, u p ≤ v p)
    (hpos : ∀ p ∈ interior K, 0 ≤ V p)
    (he : ∀ p ∈ interior K, V p*u p-classicalLap u p ≤ V p*v p-classicalLap v p) :
    ∀ p ∈ K, u p ≤ v p := by
  obtain ⟨C,hC⟩ := compact_normSq_bound K hK
  have hn := psi_nonnegative_on K C hC
  intro p hp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(psi C p+1)
  have hz : 0 < psi C p + 1 := by linarith [hn p hp]
  have hd : 0 < δ := div_pos hε hz
  have hδ : δ*(psi C p+1)=ε := div_mul_cancel₀ _ hz.ne'
  suffices le : u p ≤ v p + δ*psi C p by nlinarith
  by_contra! bad
  let W := fun x => v x + δ*psi C x
  obtain ⟨a,ha,hval,hmax⟩ := positive_interior_max K hK (fun x => u x-W x)
    (hu.sub (hv.add (scaled_continuous C δ).continuousOn))
    (fun x hx => sub_nonpos.mpr ((hboundary x hx).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (hn x hx.1))))) p hp (sub_pos.mpr bad)
  obtain ⟨eu,ru⟩ := rlap isOpen_interior h2u ha
  obtain ⟨ev,rv⟩ := rlap isOpen_interior h2v ha
  have rW : SliceRegular W a := sliceRegular_add rv (scaled_regular C δ a)
  have hl := laplacian_nonpos _ a hmax (sliceRegular_sub ru rW)
  rw [laplacian_sub ru rW] at hl
  change laplacian u a-laplacian (fun x => v x+δ*psi C x) a ≤ 0 at hl
  rw [laplacian_add rv (scaled_regular C δ a), scaled_laplacian,eu,ev] at hl
  have hval' : v a < u a := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg hd.le (hn a (interior_subset ha)))) (sub_pos.mp hval)
  have hmul := mul_le_mul_of_nonneg_left hval'.le (hpos a ha)
  linarith [he a ha]

end KWBoxLinear
