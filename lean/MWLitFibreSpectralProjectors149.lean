import MWLitModeSpectralResolution856
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Job gm-fibrespec-1208-4660b5 (planner unit gm/151/U149E, card
MWLitFibreSpectralProjectorsU149E1208).  The literal MW fibre spectral projections on the
actual fibre `KWFmu370.St`, as an explicit deterministic integer-indexed family `E149` of
continuous linear maps, and the planner's existential package theorem.

Route (planner, verbatim in spirit): `E149 a = toContinuousLinearMap (flat.symm ∘ toLin'
(cast24 (P149 a)) ∘ flat)`, with `P149` the four literal 784 rational projectors at labels
`1, 2, -1, -2` and `0` otherwise.  The matrix algebra is the accepted 856
`spectral_product`, `spectral_sum`, `spectral_eigen`, `positive_projection`, transported
through `Rat.cast` (`cast24`) and the accepted 279 equivalence `KWXprimeU0.flat`.
No `Classical.choose` in any data definition; this module does not import the skeleton. -/
open scoped BigOperators
set_option autoImplicit false

namespace MWLitFibreSpectralProjectors149
open MWLitSpModeContract784 MWLitModeSpectralResolution856

/-- The rational coefficient family: the four cases of the target, zero otherwise. -/
noncomputable def P149 (a : ℤ) : Matrix (Fin 24) (Fin 24) ℚ :=
  if a = 1 then E1coord else
  if a = 2 then E2coord else
  if a = -1 then Em1coord else
  if a = -2 then Em2coord else 0

/-- The underlying linear map `flat.symm ∘ (cast24 (P149 a)) ∘ flat` on the fibre. -/
noncomputable def Lin149 (a : ℤ) : KWFmu370.St →ₗ[ℝ] KWFmu370.St :=
  KWXprimeU0.flat.symm.toLinearMap ∘ₗ
    (Matrix.toLin' (cast24 (P149 a)) ∘ₗ KWXprimeU0.flat.toLinearMap)

/-- The explicit deterministic family of continuous linear maps on `KWFmu370.St`. -/
noncomputable def E149 (a : ℤ) : KWFmu370.St →L[ℝ] KWFmu370.St :=
  LinearMap.toContinuousLinearMap (Lin149 a)

/-- Label map matching the 856 index order `spectralProjector = ![E1, E2, Em1, Em2]`. -/
noncomputable def lab : Fin 4 → ℤ := ![1, 2, -1, -2]

/-! ## Literal apply formula -/

theorem E149_apply (a : ℤ) (v : KWFmu370.St) :
    E149 a v = KWXprimeU0.flat.symm (Matrix.mulVec (cast24 (P149 a)) (KWXprimeU0.flat v)) := by
  rfl

theorem E149_flat (a : ℤ) (v : KWFmu370.St) :
    KWXprimeU0.flat (E149 a v) = Matrix.mulVec (cast24 (P149 a)) (KWXprimeU0.flat v) := by
  rw [E149_apply]
  exact KWXprimeU0.flat.apply_symm_apply _

/-! ## Rational cast as a ring map (the 856 slot-transport helpers, restated) -/

theorem cast24_add (P Q : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 (P + Q) = cast24 P + cast24 Q :=
  map_add (Rat.castHom ℝ).mapMatrix P Q

theorem cast24_mul (P Q : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 (P * Q) = cast24 P * cast24 Q :=
  map_mul (Rat.castHom ℝ).mapMatrix P Q

theorem cast24_one : cast24 1 = 1 :=
  map_one (Rat.castHom ℝ).mapMatrix

theorem cast24_zero : cast24 0 = 0 :=
  map_zero (Rat.castHom ℝ).mapMatrix

theorem cast24_smul (q : ℚ) (P : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 (q • P) = (q : ℝ) • cast24 P :=
  Matrix.map_smul' _ _ _ (fun a b => Rat.cast_mul a b)

/-! ## The coefficient family at the four labels -/

theorem P149_one : P149 1 = E1coord := by
  rw [P149, if_pos rfl]

theorem P149_two : P149 2 = E2coord := by
  rw [P149, if_neg (show (2 : ℤ) ≠ 1 by decide), if_pos rfl]

theorem P149_neg_one : P149 (-1) = Em1coord := by
  rw [P149, if_neg (show (-1 : ℤ) ≠ 1 by decide), if_neg (show (-1 : ℤ) ≠ 2 by decide),
    if_pos rfl]

theorem P149_neg_two : P149 (-2) = Em2coord := by
  rw [P149, if_neg (show (-2 : ℤ) ≠ 1 by decide), if_neg (show (-2 : ℤ) ≠ 2 by decide),
    if_neg (show (-2 : ℤ) ≠ -1 by decide), if_pos rfl]

theorem P149_other (a : ℤ) (h1 : a ≠ 1) (h2 : a ≠ 2) (h3 : a ≠ -1) (h4 : a ≠ -2) :
    P149 a = 0 := by
  rw [P149, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

theorem P149_lab (i : Fin 4) : P149 (lab i) = spectralProjector i := by
  fin_cases i
  · exact P149_one
  · exact P149_two
  · exact P149_neg_one
  · exact P149_neg_two

theorem lab_inj : ∀ i j : Fin 4, lab i = lab j → i = j := by
  decide

theorem P149_cases (a : ℤ) : (∃ i : Fin 4, a = lab i) ∨ P149 a = 0 := by
  by_cases h1 : a = 1
  · exact Or.inl ⟨0, h1⟩
  by_cases h2 : a = 2
  · exact Or.inl ⟨1, h2⟩
  by_cases h3 : a = -1
  · exact Or.inl ⟨2, h3⟩
  by_cases h4 : a = -2
  · exact Or.inl ⟨3, h4⟩
  exact Or.inr (P149_other a h1 h2 h3 h4)

theorem mem_lab (a : ℤ) (ha : a ∈ ({-2, -1, 1, 2} : Finset ℤ)) : ∃ i : Fin 4, a = lab i := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with h | h | h | h
  · exact ⟨3, h⟩
  · exact ⟨2, h⟩
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

theorem eig_lab (i : Fin 4) : ((spectralEigenvalue i : ℚ) : ℝ) = ((lab i : ℤ) : ℝ) := by
  fin_cases i
  · show ((1 : ℚ) : ℝ) = ((1 : ℤ) : ℝ); norm_num
  · show ((2 : ℚ) : ℝ) = ((2 : ℤ) : ℝ); norm_num
  · show ((-1 : ℚ) : ℝ) = ((-1 : ℤ) : ℝ); norm_num
  · show ((-2 : ℚ) : ℝ) = ((-2 : ℤ) : ℝ); norm_num

/-! ## Matrix-level laws for `P149` (from 856, no recalculation) -/

theorem P149_mul (a b : ℤ) : P149 a * P149 b = if a = b then P149 a else 0 := by
  rcases P149_cases a with ⟨i, rfl⟩ | ha
  · rcases P149_cases b with ⟨j, rfl⟩ | hb
    · rw [P149_lab, P149_lab, spectral_product]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hij, if_neg (fun h => hij (lab_inj i j h))]
    · rw [hb, mul_zero]
      by_cases h : lab i = b
      · rw [if_pos h, h, hb]
      · rw [if_neg h]
  · rw [ha, zero_mul]
    by_cases h : a = b
    · rw [if_pos h]
    · rw [if_neg h]

theorem P149_sum : P149 (-2) + (P149 (-1) + (P149 1 + P149 2)) = 1 := by
  rw [P149_neg_two, P149_neg_one, P149_one, P149_two, ← spectral_sum]
  abel

/-! ## The five law clauses on the fibre -/

theorem E149_comp (a b : ℤ) (v : KWFmu370.St) :
    E149 a (E149 b v) = if a = b then E149 a v else 0 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    apply KWXprimeU0.flat.injective
    simp only [E149_flat]
    rw [Matrix.mulVec_mulVec, ← cast24_mul, P149_mul, if_pos rfl]
  · rw [if_neg h]
    apply KWXprimeU0.flat.injective
    simp only [E149_flat, map_zero]
    rw [Matrix.mulVec_mulVec, ← cast24_mul, P149_mul, if_neg h, cast24_zero, Matrix.zero_mulVec]

theorem E149_sum (v : KWFmu370.St) :
    (∑ a ∈ ({-2, -1, 1, 2} : Finset ℤ), E149 a v) = v := by
  have m1 : (-2 : ℤ) ∉ ({-1, 1, 2} : Finset ℤ) := by decide
  have m2 : (-1 : ℤ) ∉ ({1, 2} : Finset ℤ) := by decide
  have m3 : (1 : ℤ) ∉ ({2} : Finset ℤ) := by decide
  apply KWXprimeU0.flat.injective
  rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_singleton]
  simp only [map_add, E149_flat]
  rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec, ← cast24_add, ← cast24_add,
    ← cast24_add, P149_sum, cast24_one, Matrix.one_mulVec]

theorem E149_eig_left (i : Fin 4) (v : KWFmu370.St) :
    Matrix.mulVec (cast24 KWXprimeU0.Acoord) (KWXprimeU0.flat (E149 (lab i) v)) =
      ((lab i : ℤ) : ℝ) • KWXprimeU0.flat (E149 (lab i) v) := by
  simp only [E149_flat]
  rw [P149_lab, Matrix.mulVec_mulVec, ← cast24_mul, (spectral_eigen i).1, cast24_smul, eig_lab,
    Matrix.smul_mulVec_assoc]

theorem E149_eig_right (i : Fin 4) (v : KWFmu370.St) :
    E149 (lab i) (KWXprimeU0.flat.symm
        (Matrix.mulVec (cast24 KWXprimeU0.Acoord) (KWXprimeU0.flat v))) =
      ((lab i : ℤ) : ℝ) • E149 (lab i) v := by
  apply KWXprimeU0.flat.injective
  simp only [E149_flat, map_smul, LinearEquiv.apply_symm_apply]
  rw [P149_lab, Matrix.mulVec_mulVec, ← cast24_mul, (spectral_eigen i).2, cast24_smul, eig_lab,
    Matrix.smul_mulVec_assoc]

theorem E149_pos (v : KWFmu370.St) :
    KWXprimeU0.flat (E149 1 v + E149 2 v) =
      Matrix.mulVec (cast24 KWXprimeU0.PiCoord) (KWXprimeU0.flat v) := by
  simp only [map_add, E149_flat]
  rw [P149_one, P149_two, ← Matrix.add_mulVec, ← cast24_add, positive_projection]

/-! ## The planner's package theorem (statement verbatim from the lean_skeleton) -/

theorem exists_fibre_spectral_projectors :
    ∃ E : ℤ → (KWFmu370.St →L[ℝ] KWFmu370.St),
      (∀ (a : ℤ) (v : KWFmu370.St),
        KWXprimeU0.flat (E a v) =
          Matrix.mulVec
            (cast24 (if a = 1 then E1coord else
              if a = 2 then E2coord else
              if a = -1 then Em1coord else
              if a = -2 then Em2coord else 0))
            (KWXprimeU0.flat v)) ∧
      (∀ (a b : ℤ) (v : KWFmu370.St),
        E a (E b v) = if a = b then E a v else 0) ∧
      (∀ v : KWFmu370.St,
        (∑ a ∈ ({-2, -1, 1, 2} : Finset ℤ), E a v) = v) ∧
      (∀ a : ℤ, a ∈ ({-2, -1, 1, 2} : Finset ℤ) →
        ∀ v : KWFmu370.St,
          Matrix.mulVec (cast24 KWXprimeU0.Acoord)
              (KWXprimeU0.flat (E a v)) =
            (a : ℝ) • KWXprimeU0.flat (E a v) ∧
          E a (KWXprimeU0.flat.symm
              (Matrix.mulVec (cast24 KWXprimeU0.Acoord)
                (KWXprimeU0.flat v))) =
            (a : ℝ) • E a v) ∧
      (∀ v : KWFmu370.St,
        KWXprimeU0.flat (E 1 v + E 2 v) =
          Matrix.mulVec (cast24 KWXprimeU0.PiCoord)
            (KWXprimeU0.flat v)) := by
  refine ⟨E149, fun a v => E149_flat a v, E149_comp, E149_sum, ?_, E149_pos⟩
  intro a ha v
  obtain ⟨i, rfl⟩ := mem_lab a ha
  exact ⟨E149_eig_left i v, E149_eig_right i v⟩

end MWLitFibreSpectralProjectors149
