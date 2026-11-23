import WeakCliffordVectors

/-! Finite contraction for a symmetric integrated derivative pairing.
Symmetry will be proved by weak integration by parts, not assumed for jets. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWPrincipalSymbol KWDiracKernel
open scoped InnerProductSpace

theorem symmetric_clifford_contraction (T : Fin 4→Fin 4→ℝ)
    (hT : ∀i j,T i j=T j i) (a c : Fin 8) :
    (∑i : Fin 4,∑j : Fin 4,leftProduct i j a c*T i j)=
      (if a=c then 1 else 0)*(∑i : Fin 4,T i i) := by
  have hswap : (∑i : Fin 4,∑j : Fin 4,leftProduct j i a c*T i j)=
      ∑i : Fin 4,∑j : Fin 4,leftProduct i j a c*T i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hT j i]
  have htwo : (∑i : Fin 4,∑j : Fin 4,leftProduct i j a c*T i j)+
      (∑i : Fin 4,∑j : Fin 4,leftProduct j i a c*T i j)=
      2*((if a=c then 1 else 0)*(∑i : Fin 4,T i i)) := by
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←add_mul,left_product_symmetry]
    by_cases hac : a=c
    · simp [hac,Finset.mul_sum]
    · simp [hac]
  rw [hswap] at htwo
  linarith

theorem symbolAction_pairing (i j : Fin 4) (u v : EuclideanRows) :
    ⟪symbolAction i u,symbolAction j v⟫_ℝ=
      ∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,leftProduct i j a c*u (a,k)*v (c,k) := by
  have he : ⟪symbolAction i u,symbolAction j v⟫_ℝ=
      ∑r : Fin 8,∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,
        symbol i r a*symbol j r c*u (a,k)*v (c,k) := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro k _
    change (∑c : Fin 8,symbol j r c*v (c,k))*(∑a : Fin 8,symbol i r a*u (a,k))=_
    rw [mul_comm]
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [leftProduct,Finset.sum_mul]

theorem principalVec_pairing (J K : Fin 4→KWA3EuclideanCoordinates.EuclideanState) :
    ⟪principalVec J,principalVec K⟫_ℝ=
      ∑i : Fin 4,∑j : Fin 4,∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,
        leftProduct i j a c*fieldPack (J i) (a,k)*fieldPack (K j) (c,k) := by
  simp only [principalVec,sum_inner,inner_sum,symbolAction_pairing]
  rw [Finset.sum_comm]

end KWWeakClifford
