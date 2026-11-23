import KWBoxPoisson

noncomputable section
open Set KWBoxLinear KWCoordinateLaplacian KWScalarBox KWRLap453
open scoped ContDiff Topology
namespace KWPoisson

noncomputable def radius (n : ℕ) : ℝ := n+1
noncomputable def low (n : ℕ) : Fin 3 → ℝ := ![-radius n,-radius n,(radius n)⁻¹]
def coord (i : Fin 3) (p : Point) : ℝ := ![p.1,p.2.1,p.2.2] i
noncomputable def speed (n : ℕ) (i : Fin 3) := Real.pi/(radius n-low n i)
noncomputable def angle (n : ℕ) (i : Fin 3) (p : Point) := speed n i*(coord i p-low n i)

theorem width_pos {n : ℕ} (hn : 0 < n) (i : Fin 3) : 0 < radius n-low n i := by
  have ha : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 1 ≤ (n:ℝ)+1 := by linarith
  have hc : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hb
  rw [one_div] at hc
  fin_cases i <;> simp [low,radius] <;> linarith

theorem coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (coord i) := by
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd

theorem angle_smooth (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (angle n i) :=
  contDiff_const.mul ((coord_smooth i).sub contDiff_const)

theorem rect {n : ℕ} {p : Point} : p ∈ domain n ↔ ∀ i, coord i p ∈ Icc (low n i) (radius n) := by
  simp only [domain,box,step,one_div,inv_inv,mem_prod,mem_Icc]
  constructor
  · rintro ⟨hx,hw,hy⟩ i
    fin_cases i <;> first | exact hx | exact hw | exact hy
  · intro h
    exact ⟨h 0,h 1,h 2⟩

theorem rect_int {n : ℕ} {p : Point} :
    p ∈ interior (domain n) ↔ ∀ i, coord i p ∈ Ioo (low n i) (radius n) := by
  simp only [domain,box,interior_prod_eq,interior_Icc,step,one_div,inv_inv,mem_prod,mem_Ioo]
  constructor
  · rintro ⟨hx,hw,hy⟩ i
    fin_cases i <;> first | exact hx | exact hw | exact hy
  · intro h
    exact ⟨h 0,h 1,h 2⟩

theorem face {n : ℕ} {p : Point} (hp : p ∈ domain n \ interior (domain n)) :
    ∃ i, coord i p = low n i ∨ coord i p = radius n := by
  by_contra! h
  exact hp.2 (rect_int.mpr (fun i =>
    ⟨lt_of_le_of_ne ((rect.mp hp.1 i).1) (h i).1.symm,lt_of_le_of_ne ((rect.mp hp.1 i).2) (h i).2⟩))

theorem speed_pos {n : ℕ} (hn : 0 < n) (i : Fin 3) : 0 < speed n i := div_pos Real.pi_pos (width_pos hn i)

theorem angle_top {n : ℕ} (hn : 0 < n) (i : Fin 3) :
    speed n i*(radius n-low n i) = Real.pi := div_mul_cancel₀ _ (width_pos hn i).ne'

theorem angle_mem {n : ℕ} (hn : 0 < n) (i : Fin 3) (x : domain n) : angle n i x ∈ Icc 0 Real.pi := by
  obtain ⟨a,b⟩ := rect.mp x.property i
  exact ⟨mul_nonneg (speed_pos hn i).le (sub_nonneg.mpr a),
    (mul_le_mul_of_nonneg_left (sub_le_sub_right b _) (speed_pos hn i).le).trans_eq (angle_top hn i)⟩

theorem angle_in {n : ℕ} (hn : 0 < n) (i : Fin 3) {p : Point} (hp : p ∈ interior (domain n)) :
    angle n i p ∈ Ioo 0 Real.pi := by
  obtain ⟨a,b⟩ := rect_int.mp hp i
  exact ⟨mul_pos (speed_pos hn i) (sub_pos.mpr a),
    (mul_lt_mul_of_pos_left (sub_lt_sub_right b _) (speed_pos hn i)).trans_eq (angle_top hn i)⟩

/-- Restriction to a closed physical box. -/
noncomputable def onBox (n : ℕ) (f : Point → ℝ) (hf : Continuous f) : Field n :=
  ⟨fun x => f x,hf.comp continuous_subtype_val⟩

theorem reg_lap {f : Point → ℝ} (hf : ContDiff ℝ 2 f) (p : Point) :
    laplacian f p = classicalLap f p :=
  (rlap isOpen_univ hf.contDiffOn (mem_univ p)).1

theorem lap_add {f g : Point → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : Point) :
    classicalLap (fun x => f x+g x) p = classicalLap f p+classicalLap g p := by
  rw [← reg_lap (hf.add hg), ← reg_lap hf, ← reg_lap hg]
  exact laplacian_add (rlap isOpen_univ hf.contDiffOn (mem_univ p)).2 (rlap isOpen_univ hg.contDiffOn (mem_univ p)).2

theorem lap_scale {f : Point → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (p : Point) :
    classicalLap (fun x => c*f x) p = c*classicalLap f p := by
  have h1 : ∀ x, DifferentiableAt ℝ f x := fun x => hf.differentiable (by norm_num) x
  have e : fderiv ℝ (fun x => c*f x) = fun x => c • fderiv ℝ f x := by
    funext x
    exact fderiv_const_smul (h1 x) c
  have h2 := hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1≤2)
  unfold classicalLap
  rw [e,fderiv_const_smul (h2.differentiable (by norm_num) p) c]
  simp [mul_add]

end KWPoisson
