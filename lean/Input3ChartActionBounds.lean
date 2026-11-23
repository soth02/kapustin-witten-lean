import Input3FiniteImageNorm

open Set KWTargetPerturbation KWFprime255
set_option autoImplicit false
noncomputable section
namespace Input3Shell

abbrev ChartBdd (H : Point → KWFmu370.St) := BddAbove (VSet H) ∧ BddAbove (HSet H)

theorem bounds {H : Point → KWFmu370.St} (hb : ChartBdd H) : 0 ≤ NN H ∧ RhoBound (NN H) H := by
  have hv := sSup_VSet_nonneg hb.1
  have hh := sSup_HSet_nonneg hb.2
  refine ⟨add_nonneg hv hh,fun p hp => ?_, fun p hp q hq hdist => ?_⟩
  · have hx := le_csSup hb.1 (Set.mem_insert_of_mem 0 (show ‖H p‖ ∈ {r | ∃ z ∈ KWMW268.Q0box 0, r = ‖H z‖} from ⟨p,hp,rfl⟩))
    exact hx.trans (le_add_of_nonneg_right hh)
  · by_cases hpq : p = q
    · subst q
      simp [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]
    · have hdpos := dist_pos.mpr hpq
      have ht : 0 < (dist p q / p 3) ^ (1/3:ℝ) := Real.rpow_pos_of_pos (div_pos hdpos (pos3 hp)) _
      have hm : ‖H p-H q‖ / (dist p q / p 3) ^ (1/3:ℝ) ∈ HSet H :=
        Set.mem_insert_of_mem _ ⟨p,hp,q,hq,hdpos,hdist,rfl⟩
      exact (div_le_iff₀ ht).mp ((le_csSup hb.2 hm).trans (le_add_of_nonneg_left hv))

theorem norm_of_bounds {H : Point → KWFmu370.St} {V W : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hv : ∀ p ∈ KWMW268.Q0box 0, ‖H p‖ ≤ V)
    (hw : ∀ p ∈ KWMW268.Q0box 0, ∀ q ∈ KWMW268.Q0box 0, 0 < dist p q → dist p q ≤ p 3 / 2 →
      ‖H p - H q‖ ≤ W * (dist p q / p 3) ^ (1/3:ℝ)) :
    ChartBdd H ∧ NN H ≤ V + W := by
  have u : V ∈ upperBounds (VSet H) := by
    rintro r (rfl | ⟨p,hp,rfl⟩)
    · exact hV
    · exact hv p hp
  have v : W ∈ upperBounds (HSet H) := by
    rintro r (rfl | ⟨p,hp,q,hq,hd,hd',rfl⟩)
    · exact hW
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (div_pos hd (pos3 hp)) _)).mpr (hw p hp q hq hd hd')
  exact ⟨⟨⟨V,u⟩,⟨W,v⟩⟩,add_le_add (csSup_le (Set.insert_nonempty _ _) u) (csSup_le (Set.insert_nonempty _ _) v)⟩

open Input3SourceCutoffs MWLitSpectralMassBounds155 MWLitFibreSpectralProjectors149
abbrev Sspec := sspecOf E149

/-- The prescribed physical mass acts boundedly on the entire original chart Hölder norm. -/
theorem mass_norm (i : Fin 5) (H : Point → KWFmu370.St) (hH : ChartBdd H) :
    ChartBdd (fun p => mass i p (H p)) ∧ NN (fun p => mass i p (H p)) ≤ 4 * Sspec * NN H := by
  obtain ⟨hN,hR⟩ := bounds hH
  obtain ⟨hS,hv,_,hd⟩ := massBounds E149
  have hs : 0 ≤ Sspec * NN H := mul_nonneg hS hN
  have op (p : Point) (hp : p ∈ KWMW268.Q0box 0) : ‖mass i p‖ ≤ Sspec :=
    hv i _ hp.2.1.le hp.2.2.le
  have h := norm_of_bounds (H:=fun p => mass i p (H p)) hs (V:=Sspec*NN H)
    (W:=3*Sspec*NN H) (by positivity) (fun p hp =>
      ((mass i p).le_opNorm _).trans (mul_le_mul (op p hp) (hR.1 p hp) (norm_nonneg _) hS)) (by
    intro p hp q hq hdist hhalf
    let d := dist p q / p 3
    have hy := pos3 hp
    have hd0 : 0 ≤ d := (div_pos hdist hy).le
    have hd1 : d ≤ 1 := (div_le_one hy).mpr (by linarith)
    have hdy : |p 3 - q 3| ≤ d * p 3 := by
      rw [div_mul_cancel₀ _ hy.ne']
      exact (Real.dist_eq ..) ▸ dist_le_pi_dist p q 3
    have hm : ‖mass i p - mass i q‖ ≤ 2*Sspec*d^(1/3:ℝ) :=
      hd i _ _ d hy hp.2.2.le hq.2.1.le hq.2.2.le hd0 hd1 hdy
    have hsplit : mass i p (H p) - mass i q (H q) =
        mass i p (H p - H q) + (mass i p - mass i q) (H q) := by simp [map_sub]
    rw [hsplit]
    refine (norm_add_le ..).trans ?_
    have hx := ((mass i p).le_opNorm _).trans (mul_le_mul (op p hp) (hR.2 p hp q hq hhalf) (norm_nonneg _) hS)
    have hz := ((mass i p - mass i q).le_opNorm _).trans (mul_le_mul hm (hR.1 q hq) (norm_nonneg _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg hd0 _)))
    change _ ≤ 3*Sspec*NN H*d^(1/3:ℝ)
    calc _ ≤ Sspec * (NN H * d^(1/3:ℝ)) + (2*Sspec*d^(1/3:ℝ))*NN H := add_le_add hx hz
         _ = _ := by ring)
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

end Input3Shell
