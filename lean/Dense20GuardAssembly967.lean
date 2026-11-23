import Dense20Entries967
set_option autoImplicit false
namespace Dense20GuardAssembly967
open Dense20967

theorem row20 (z : ℝ) (j : Fin 48)
    (hg : ∃ g : Fin 8, (20 : Fin 48).val ∈ idx g ∧ j.val ∈ idx g) :
    Q z 20 j = Pclear z 20 j := by
  rcases hg with ⟨g, hig, hjg⟩
  change 20 ∈ idx g at hig
  fin_cases g <;> norm_num [idx, Fin.coe_ofNat_eq_mod] at hig
  change j.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] at hjg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjg
  rcases hjg with h1 | h5 | h10 | h15 | h20 | h26 | h28 | h35 | h36 | h43

  · have ej : j = 1 := Fin.ext h1
    subst j
    exact Dense20Entries967.entry20_1 z

  · have ej : j = 5 := Fin.ext h5
    subst j
    exact Dense20Entries967.entry20_5 z

  · have ej : j = 10 := Fin.ext h10
    subst j
    exact Dense20Entries967.entry20_10 z

  · have ej : j = 15 := Fin.ext h15
    subst j
    exact Dense20Entries967.entry20_15 z

  · have ej : j = 20 := Fin.ext h20
    subst j
    exact Dense20Entries967.entry20_20 z

  · have ej : j = 26 := Fin.ext h26
    subst j
    exact Dense20Entries967.entry20_26 z

  · have ej : j = 28 := Fin.ext h28
    subst j
    exact Dense20Entries967.entry20_28 z

  · have ej : j = 35 := Fin.ext h35
    subst j
    exact Dense20Entries967.entry20_35 z

  · have ej : j = 36 := Fin.ext h36
    subst j
    exact Dense20Entries967.entry20_36 z

  · have ej : j = 43 := Fin.ext h43
    subst j
    exact Dense20Entries967.entry20_43 z

theorem row44 (z : ℝ) (j : Fin 48)
    (hg : ∃ g : Fin 8, (44 : Fin 48).val ∈ idx g ∧ j.val ∈ idx g) :
    Q z 44 j = Pclear z 44 j := by
  rcases hg with ⟨g, hig, hjg⟩
  change 44 ∈ idx g at hig
  fin_cases g <;> norm_num [idx, Fin.coe_ofNat_eq_mod] at hig
  change j.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] at hjg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjg
  rcases hjg with h2 | h4 | h11 | h12 | h19 | h25 | h29 | h34 | h39 | h44

  · have ej : j = 2 := Fin.ext h2
    subst j
    exact Dense20Entries967.entry44_2 z

  · have ej : j = 4 := Fin.ext h4
    subst j
    exact Dense20Entries967.entry44_4 z

  · have ej : j = 11 := Fin.ext h11
    subst j
    exact Dense20Entries967.entry44_11 z

  · have ej : j = 12 := Fin.ext h12
    subst j
    exact Dense20Entries967.entry44_12 z

  · have ej : j = 19 := Fin.ext h19
    subst j
    exact Dense20Entries967.entry44_19 z

  · have ej : j = 25 := Fin.ext h25
    subst j
    exact Dense20Entries967.entry44_25 z

  · have ej : j = 29 := Fin.ext h29
    subst j
    exact Dense20Entries967.entry44_29 z

  · have ej : j = 34 := Fin.ext h34
    subst j
    exact Dense20Entries967.entry44_34 z

  · have ej : j = 39 := Fin.ext h39
    subst j
    exact Dense20Entries967.entry44_39 z

  · have ej : j = 44 := Fin.ext h44
    subst j
    exact Dense20Entries967.entry44_44 z

end Dense20GuardAssembly967
