import KerRealCubicalShellPartition955Consumer
import KerRealRectangularGreen956
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace KerRealCubicalGreenAssembly958
abbrev Z := KerRealE1SymbolBridge924.Z

open KerRealCubicalShellPartition955 (lo hi indices shell closedBox lo_zero lo_one lo_two
  hi_zero hi_one hi_two lo_lt_hi zero_not_mem_closedBox)

noncomputable def faceFlux (phi : Z → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin 3,
    ((∫ w in Set.Icc (fun _ : Fin 2 => -s) (fun _ => s),
       KerRealGreenDifferential954.greenField phi (Fin.insertNth j s w) j) -
     (∫ w in Set.Icc (fun _ : Fin 2 => -s) (fun _ => s),
       KerRealGreenDifferential954.greenField phi (Fin.insertNth j (-s) w) j))

/-- Flux of the `j`-th Green-field component through the slice `x j = c` over the
tangential 955-box with indices `β`, its free coordinates ordered by `j.succAbove`. -/
noncomputable def sliceFlux (phi : Z → ℝ) (R eps : ℝ) (j : Fin 3) (c : ℝ)
    (β : Fin 2 → Fin 3) : ℝ :=
  ∫ x in Set.Icc (fun k => lo R eps (β k)) (fun k => hi R eps (β k)),
    KerRealGreenDifferential954.greenField phi (Fin.insertNth j c x) j

/-- Reindexing by the normal index `α j` and the tangential indices `α ∘ j.succAbove`. -/
theorem sum_reindex (j : Fin 3) (g : Fin 3 → (Fin 2 → Fin 3) → ℝ) :
    ∑ α : Fin 3 → Fin 3, g (α j) (α ∘ j.succAbove) =
      ∑ t : Fin 3, ∑ β : Fin 2 → Fin 3, g t β := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin 3 => Fin 3) j).symm
    (fun α => g (α j) (α ∘ j.succAbove)) (fun x => g x.1 x.2) (fun _ => rfl)

/-- Generic finite cancellation over the 26 shell boxes: every normal column telescopes
to its outer faces, and the central column also keeps the two inner faces. -/
theorem finite_cancel (R eps : ℝ) (F : Fin 3 → ℝ → (Fin 2 → Fin 3) → ℝ) :
    ∑ α ∈ indices, ∑ j : Fin 3,
      (F j (hi R eps (α j)) (α ∘ j.succAbove) - F j (lo R eps (α j)) (α ∘ j.succAbove)) =
    ∑ j : Fin 3, ∑ β : Fin 2 → Fin 3, (F j R β - F j (-R) β) -
      ∑ j : Fin 3, (F j eps (fun _ => 1) - F j (-eps) (fun _ => 1)) := by
  have hc : (fun _ => (1 : Fin 3)) ∈ (Finset.univ : Finset (Fin 3 → Fin 3)) :=
    Finset.mem_univ _
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 3 → Fin 3))
    (fun α : Fin 3 → Fin 3 => ∑ j : Fin 3,
      (F j (hi R eps (α j)) (α ∘ j.succAbove) - F j (lo R eps (α j)) (α ∘ j.succAbove))) hc
  have hall : ∑ α : Fin 3 → Fin 3, ∑ j : Fin 3,
      (F j (hi R eps (α j)) (α ∘ j.succAbove) - F j (lo R eps (α j)) (α ∘ j.succAbove)) =
      ∑ j : Fin 3, ∑ β : Fin 2 → Fin 3, (F j R β - F j (-R) β) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_reindex j (fun t β => F j (hi R eps t) β - F j (lo R eps t) β),
      Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [lo_zero, lo_one, lo_two, hi_zero, hi_one, hi_two]
    ring
  have hcen : (∑ j : Fin 3,
      (F j (hi R eps ((fun _ => (1 : Fin 3)) j)) ((fun _ => (1 : Fin 3)) ∘ j.succAbove) -
        F j (lo R eps ((fun _ => (1 : Fin 3)) j)) ((fun _ => (1 : Fin 3)) ∘ j.succAbove))) =
      ∑ j : Fin 3, (F j eps (fun _ => 1) - F j (-eps) (fun _ => 1)) := by
    simp only [lo_one, hi_one]
    rfl
  have hidx : indices = Finset.univ.erase (fun _ => (1 : Fin 3)) := rfl
  rw [hidx]
  linarith [hsplit, hall, hcen]

/-- The Green field vanishes off the topological support of `phi`. -/
theorem greenField_eq_zero_of_not_mem_tsupport (phi : Z → ℝ) {q : Z}
    (hq : q ∉ tsupport phi) (j : Fin 3) :
    KerRealGreenDifferential954.greenField phi q j = 0 := by
  have hev : phi =ᶠ[nhds q] 0 := not_mem_tsupport_iff_eventuallyEq.mp hq
  have h0 : phi q = 0 := hev.eq_of_nhds
  have ht : Filter.Tendsto (fun s : ℝ => Function.update q j s) (nhds (q j)) (nhds q) := by
    have h := ((continuous_const (y := q)).update j continuous_id).tendsto (q j)
    simpa only [id, Function.update_eq_self] using h
  have hline : (fun s : ℝ => phi (Function.update q j s)) =ᶠ[nhds (q j)]
      fun _ => (0 : ℝ) := ht.eventually hev
  have hd : KerRealE1SymbolBridge924.coordDeriv phi q j = 0 := by
    unfold KerRealE1SymbolBridge924.coordDeriv
    rw [hline.deriv_eq]
    exact deriv_const _ _
  simp only [KerRealGreenDifferential954.greenField, h0, hd, mul_zero, add_zero]

/-- Outer slices vanish: a point with a coordinate equal to `±R` lies outside `tsupport phi`. -/
theorem sliceFlux_outer (phi : Z → ℝ) (R eps : ℝ)
    (hsupp : ∀ q ∈ tsupport phi, ∀ j : Fin 3, -R < q j ∧ q j < R)
    (j : Fin 3) (β : Fin 2 → Fin 3) :
    sliceFlux phi R eps j R β = 0 ∧ sliceFlux phi R eps j (-R) β = 0 := by
  have hup : ∀ x : Fin 2 → ℝ,
      KerRealGreenDifferential954.greenField phi (Fin.insertNth j R x) j = 0 := by
    intro x
    refine greenField_eq_zero_of_not_mem_tsupport phi (fun hq => ?_) j
    have h := (hsupp _ hq j).2
    rw [Fin.insertNth_apply_same] at h
    exact lt_irrefl R h
  have hlow : ∀ x : Fin 2 → ℝ,
      KerRealGreenDifferential954.greenField phi (Fin.insertNth j (-R) x) j = 0 := by
    intro x
    refine greenField_eq_zero_of_not_mem_tsupport phi (fun hq => ?_) j
    have h := (hsupp _ hq j).1
    rw [Fin.insertNth_apply_same] at h
    exact lt_irrefl (-R) h
  exact ⟨by simp only [sliceFlux, hup, integral_zero],
    by simp only [sliceFlux, hlow, integral_zero]⟩

theorem punctured_cube_green
    (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphi_cpt : HasCompactSupport phi)
    (R eps : ℝ) (heps : 0 < eps) (hepsR : eps < R)
    (hsupp : ∀ q ∈ tsupport phi, ∀ j : Fin 3, -R < q j ∧ q j < R) :
    IntegrableOn (fun q => KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
      (KerRealCubicalShellPartition955.shell R eps) (volume : Measure Z) ∧
    (∫ q in KerRealCubicalShellPartition955.shell R eps,
      KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q) =
      -faceFlux phi eps := by
  refine ⟨(KerRealNewtonianTestIntegrability944.newtonian_laplacian_test_integrable
    phi hphi hphi_cpt).integrableOn, ?_⟩
  have hbox : ∀ α ∈ indices,
      (∫ q in closedBox R eps α, KerRealPuncturedKernel933.newtonian q *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q) =
      ∑ j : Fin 3, (sliceFlux phi R eps j (hi R eps (α j)) (α ∘ j.succAbove) -
        sliceFlux phi R eps j (lo R eps (α j)) (α ∘ j.succAbove)) := fun α hα =>
    (KerRealRectangularGreen956.rectangular_green phi hphi
      (fun j => lo R eps (α j)) (fun j => hi R eps (α j))
      (fun j => lo_lt_hi heps hepsR (α j)) (zero_not_mem_closedBox heps hα)).2.2
  rw [(KerRealCubicalShellPartition955Consumer.newtonian_laplacian_shell_partition
      phi hphi hphi_cpt R eps heps hepsR).2, Finset.sum_congr rfl hbox,
    finite_cancel R eps (sliceFlux phi R eps)]
  have hR : ∀ (j : Fin 3) (β : Fin 2 → Fin 3), sliceFlux phi R eps j R β = 0 :=
    fun j β => (sliceFlux_outer phi R eps hsupp j β).1
  have hmR : ∀ (j : Fin 3) (β : Fin 2 → Fin 3), sliceFlux phi R eps j (-R) β = 0 :=
    fun j β => (sliceFlux_outer phi R eps hsupp j β).2
  simp only [hR, hmR, sub_self, Finset.sum_const_zero, zero_sub]
  simp only [sliceFlux, faceFlux, lo_one, hi_one]

end KerRealCubicalGreenAssembly958
