import D11FamilyEntries657A
import D11FamilyEntries657B
import D11FamilyEntries657C
import D11FamilyEntries657D
import D11FamilyEntries657E
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial658
open CPhysUnit557DenseRows11Polynomial657

theorem group11 (g : Fin 8) (h : 11 ∈ idx g) : g = 2 := by
  fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at h ⊢

theorem group35 (g : Fin 8) (h : 35 ∈ idx g) : g = 1 := by
  fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at h ⊢

theorem guard11_44 : ∃ g : Fin 8, (11 : Fin 48).val ∈ idx g ∧ (44 : Fin 48).val ∈ idx g := by
  exact ⟨2, by norm_num [idx2_657, Fin.coe_ofNat_eq_mod],
    by norm_num [idx2_657, Fin.coe_ofNat_eq_mod]⟩
theorem guard35_43 : ∃ g : Fin 8, (35 : Fin 48).val ∈ idx g ∧ (43 : Fin 48).val ∈ idx g := by
  exact ⟨1, by norm_num [idx1_657, Fin.coe_ofNat_eq_mod],
    by norm_num [idx1_657, Fin.coe_ofNat_eq_mod]⟩
theorem nonmember11_1 : ¬ ∃ g : Fin 8, (11 : Fin 48).val ∈ idx g ∧ (1 : Fin 48).val ∈ idx g := by
  rintro ⟨g, hi, hj⟩
  have hg := group11 g hi
  subst g
  norm_num [idx2_657, Fin.coe_ofNat_eq_mod] at hj

theorem dispatch11 (z : ℝ) (j : Fin 48)
    (hg : ∃ g : Fin 8, 11 ∈ idx g ∧ j.val ∈ idx g) :
    Q z 11 j = Pclear z 11 j := by
  have hj : j.val ∈ idx 2 := by
    obtain ⟨g, hi, hj⟩ := hg
    have he := group11 g hi
    subst g
    exact hj
  norm_num [idx2_657] at hj
  rcases hj with h2 | h4 | h11 | h12 | h19 | h25 | h29 | h34 | h39 | h44
  · have he : j = 2 := Fin.ext h2
    subst j
    exact entry_11_2 z
  · have he : j = 4 := Fin.ext h4
    subst j
    exact entry_11_4 z
  · have he : j = 11 := Fin.ext h11
    subst j
    exact entry_11_11 z
  · have he : j = 12 := Fin.ext h12
    subst j
    exact entry_11_12 z
  · have he : j = 19 := Fin.ext h19
    subst j
    exact entry_11_19 z
  · have he : j = 25 := Fin.ext h25
    subst j
    exact entry_11_25 z
  · have he : j = 29 := Fin.ext h29
    subst j
    exact entry_11_29 z
  · have he : j = 34 := Fin.ext h34
    subst j
    exact entry_11_34 z
  · have he : j = 39 := Fin.ext h39
    subst j
    exact entry_11_39 z
  · have he : j = 44 := Fin.ext h44
    subst j
    exact entry_11_44 z

theorem dispatch35 (z : ℝ) (j : Fin 48)
    (hg : ∃ g : Fin 8, 35 ∈ idx g ∧ j.val ∈ idx g) :
    Q z 35 j = Pclear z 35 j := by
  have hj : j.val ∈ idx 1 := by
    obtain ⟨g, hi, hj⟩ := hg
    have he := group35 g hi
    subst g
    exact hj
  norm_num [idx1_657] at hj
  rcases hj with h1 | h5 | h10 | h15 | h20 | h26 | h28 | h35 | h36 | h43
  · have he : j = 1 := Fin.ext h1
    subst j
    exact entry_35_1 z
  · have he : j = 5 := Fin.ext h5
    subst j
    exact entry_35_5 z
  · have he : j = 10 := Fin.ext h10
    subst j
    exact entry_35_10 z
  · have he : j = 15 := Fin.ext h15
    subst j
    exact entry_35_15 z
  · have he : j = 20 := Fin.ext h20
    subst j
    exact entry_35_20 z
  · have he : j = 26 := Fin.ext h26
    subst j
    exact entry_35_26 z
  · have he : j = 28 := Fin.ext h28
    subst j
    exact entry_35_28 z
  · have he : j = 35 := Fin.ext h35
    subst j
    exact entry_35_35 z
  · have he : j = 36 := Fin.ext h36
    subst j
    exact entry_35_36 z
  · have he : j = 43 := Fin.ext h43
    subst j
    exact entry_35_43 z

theorem guarded (z : ℝ) (i j : Fin 48) (hi : i.val = 11 ∨ i.val = 35)
    (hg : ∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g) :
    Q z i j = Pclear z i j := by
  have hi' : i = 11 ∨ i = 35 := hi.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases hi' with rfl | rfl
  · exact dispatch11 z j hg
  · exact dispatch35 z j hg

theorem first11 (z : ℝ) : Q z 11 44 = Pclear z 11 44 :=
  guarded z 11 44 (Or.inl rfl) guard11_44
theorem first35 (z : ℝ) : Q z 35 43 = Pclear z 35 43 :=
  guarded z 35 43 (Or.inr rfl) guard35_43
end CPhysUnit557DenseRows11Polynomial658
