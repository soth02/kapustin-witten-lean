import ConnectionGeometryPolynomial
import OrdinaryLeadingCancellation

noncomputable section
namespace KWFiniteGeometryBounds
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWConnectionGeometryPolynomial KWOrdinaryLeadingCancellation

private theorem entry_bound (G : Geometry) (i j : Fin 3) : |G.1.1 i j|≤‖G‖ := by
  exact (norm_le_pi_norm (G.1.1 i) j).trans
    ((norm_le_pi_norm G.1.1 i).trans ((norm_fst_le G.1).trans (norm_fst_le G)))

theorem direction_bound (G : Geometry) : ‖direction G‖≤max ‖G‖ 1 := by
  have h0 : 0≤max ‖G‖ 1 := (norm_nonneg G).trans (le_max_left _ _)
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [direction,extendPoint,coordinateVector,Pi.single_apply]
  all_goals exact Or.inl (entry_bound G _ _)

theorem direction_difference (G H : Geometry) : ‖direction G-direction H‖≤‖G-H‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (G-H))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (G-H))).mpr
  intro j
  have hh (a b : Fin 3) : |G.1.1 a b-H.1.1 a b|≤‖G-H‖ := entry_bound (G-H) a b
  fin_cases i <;> fin_cases j <;> simp [direction,extendPoint,coordinateVector,Pi.single_apply]
  all_goals exact hh _ _

def contract (D : Fin 4→Point) (J : Fin 4→Fields) : Fin 4→Fields :=
  fun i => ∑a:Fin 4,D i a • J a

theorem contract_bound (D : Fin 4→Point) (J : Fin 4→Fields) :
    ‖contract D J‖≤4*‖D‖*‖J‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (norm_sum_le _ _).trans
  calc
    ∑a:Fin 4,‖D i a • J a‖≤∑_a:Fin 4,‖D‖*‖J‖ := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm (D i) a).trans (norm_le_pi_norm D i))
        (norm_le_pi_norm J a) (norm_nonneg _) (norm_nonneg _)
    _=4*‖D‖*‖J‖ := by simp; ring

theorem contract_difference (D E : Fin 4→Point) (J : Fin 4→Fields) :
    ‖contract D J-contract E J‖≤4*‖D-E‖*‖J‖ := by
  have he : contract D J-contract E J=contract (D-E) J := by
    ext i j k
    simp [contract,sub_smul,Finset.sum_sub_distrib]
  rw [he]
  exact contract_bound _ _

def spinVector (G : Geometry) (i : Fin 3) : Vec :=
  ![G.1.2 2 1 i,G.1.2 0 2 i,G.1.2 1 0 i]

theorem spinVector_bound (G : Geometry) : ‖spinVector G‖≤‖G‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr
  intro j
  have hh (a b : Fin 3) : |G.1.2 a b i|≤‖G‖ :=
    (norm_le_pi_norm (G.1.2 a b) i).trans ((norm_le_pi_norm (G.1.2 a) b).trans
      ((norm_le_pi_norm G.1.2 a).trans ((norm_snd_le G.1).trans (norm_fst_le G))))
  fin_cases j <;> simp [spinVector] <;> exact hh _ _

theorem spinVector_difference (G H : Geometry) :
    ‖spinVector G-spinVector H‖≤‖G-H‖ := by
  have he : spinVector G-spinVector H=spinVector (G-H) := by
    ext i j
    fin_cases j <;> rfl
  rw [he]
  exact spinVector_bound _

private theorem omega_bound (k : Fin 3→Vec) (a b i : Fin 4) :
    |KWOrdinaryLeadingCancellation.omega k a b i|≤‖k‖ := by
  have hh (j l : Fin 3) : |k j l|≤‖k‖ :=
    (norm_le_pi_norm (k j) l).trans (norm_le_pi_norm k j)
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [KWOrdinaryLeadingCancellation.omega,extendSpin,abs_neg]
  all_goals exact hh _ _

theorem structure_bound (k : Fin 3→Vec) : ‖frameStructure k‖≤2*‖k‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖KWOrdinaryLeadingCancellation.omega k a j i-KWOrdinaryLeadingCancellation.omega k a i j‖≤_
  apply (norm_sub_le _ _).trans
  have h1:=omega_bound k a j i
  have h2:=omega_bound k a i j
  change |KWOrdinaryLeadingCancellation.omega k a j i|+|KWOrdinaryLeadingCancellation.omega k a i j|≤_
  linarith

theorem divergence_bound (k : Fin 3→Vec) : ‖divergences k‖≤4*‖k‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (norm_sum_le _ _).trans
  calc
    ∑j:Fin 4,‖KWOrdinaryLeadingCancellation.omega k j i j‖≤∑_j:Fin 4,‖k‖ :=
      Finset.sum_le_sum (fun j _=>omega_bound k j i j)
    _=4*‖k‖ := by simp

private theorem omega_sub (k l : Fin 3→Vec) (a b i : Fin 4) :
    KWOrdinaryLeadingCancellation.omega (k-l) a b i=KWOrdinaryLeadingCancellation.omega k a b i-KWOrdinaryLeadingCancellation.omega l a b i := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [KWOrdinaryLeadingCancellation.omega,extendSpin] <;> ring

theorem structure_difference (k l : Fin 3→Vec) :
    ‖frameStructure k-frameStructure l‖≤2*‖k-l‖ := by
  have he : frameStructure k-frameStructure l=frameStructure (k-l) := by
    ext i j a
    simp only [frameStructure,Pi.sub_apply,omega_sub]
    ring
  rw [he]
  exact structure_bound _

theorem divergence_difference (k l : Fin 3→Vec) :
    ‖divergences k-divergences l‖≤4*‖k-l‖ := by
  have he : divergences k-divergences l=divergences (k-l) := by
    ext i
    simp only [divergences,Pi.sub_apply,omega_sub,Finset.sum_sub_distrib]
  rw [he]
  exact divergence_bound _

end KWFiniteGeometryBounds
