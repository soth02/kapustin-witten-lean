import Face329
/-! Job 329: `ExtSeam268`, `ExtXlamS` and `BPropS` from the PLAIN support binder `Omega n ⊆ Q0box k`
(no tangential margin). Near a slab point `p` the periodic lift equals `F (q - c σ)` for one of at
most eight lattice shifts `c σ` (`σ : Fin 3 → Bool` chooses, per tangential coordinate, the
representative below or above the seam). If some coordinate of `p` sits on the seam, every `p - c σ`
is a face point of `Q0box k`, where `F` and `fderiv F` vanish (Face329), so the lift is `o(|q - p|)`
and differentiable at `p` with derivative `0`. Otherwise the shift is unique and the lift is a
translate of `F` near `p` (attempt 1's interior case). -/
noncomputable section
open Set Filter
open scoped Topology Classical

namespace KWExtXlamS329
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWExtXlamS314

/-- Local structure of the `Ico (-a) a` representative near `x0`: for a unique `m`, either the fixed
translate `x - m 2a`, or (only when `x0` itself represents the seam `-a`) the translate `x - (m-1) 2a`. -/
theorem loc (k : ℕ) (x0 : ℝ) : ∃ m : ℤ, e k x0 = x0 - m * (2 * a k) ∧ ∃ η > 0, ∀ x, |x - x0| < η →
    e k x = x - m * (2 * a k) ∨ (e k x0 = -a k ∧ e k x = x - (m - 1) * (2 * a k)) := by
  obtain ⟨m, hm⟩ := e_rep k x0
  have hmem := e_mem k x0
  have ha := a_pos k
  refine ⟨m, hm, ?_⟩
  rcases eq_or_lt_of_le hmem.1 with h | h
  · refine ⟨a k, ha, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    by_cases hc : -a k ≤ x - m * (2 * a k)
    · left; exact e_eq k x m ⟨hc, by linarith⟩
    · push_neg at hc
      right; refine ⟨h.symm, ?_⟩
      have e1 := e_eq k x (m - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [e1]; push_cast; ring
  · refine ⟨min (e k x0 + a k) (-a k + 2 * a k - e k x0), lt_min (by linarith) (by linarith [hmem.2]),
      fun x hx => Or.inl (e_eq k x m ?_)⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have h1 := min_le_left (e k x0 + a k) (-a k + 2 * a k - e k x0)
    have h2 := min_le_right (e k x0 + a k) (-a k + 2 * a k - e k x0)
    constructor <;> linarith

/-- CORE (plain binder): if `F` is differentiable on `halfSpace` and zero on `halfSpace \ Q0box k`,
the periodic lift of its extension is differentiable on the slab. No margin. -/
theorem diff_lift_plain (k : ℕ) (F : StateField) (hF : DifferentiableOn ℝ F halfSpace)
    (h0 : ∀ z ∈ halfSpace, z ∉ Q0box k → F z = 0) :
    DifferentiableOn ℝ (lift k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F))) Slab := by
  intro p hp
  refine DifferentiableAt.differentiableWithinAt ?_
  have hco : ∀ (i : Fin 4) (q : Point), |q i - p i| ≤ dist q p := fun i q => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist q p i
  have hA : ∀ j : Fin 3, ∃ m : ℤ, e k (p (Fin.castSucc j)) = p (Fin.castSucc j) - m * (2 * a k) ∧
      ∃ η > 0, ∀ x, |x - p (Fin.castSucc j)| < η → e k x = x - m * (2 * a k) ∨
        (e k (p (Fin.castSucc j)) = -a k ∧ e k x = x - (m - 1) * (2 * a k)) := fun j => loc k _
  choose m hm η hη hloc using hA
  set η0 : ℝ := Finset.univ.inf' Finset.univ_nonempty η with hη0
  have hη0p : 0 < η0 := (Finset.lt_inf'_iff _).2 (fun j _ => hη j)
  have hη0le : ∀ j, η0 ≤ η j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  let c : (Fin 3 → Bool) → Point := fun σ i =>
    if h : (i : ℕ) < 3 then ((m ⟨i, h⟩ : ℝ) - (if σ ⟨i, h⟩ then 1 else 0)) * (2 * a k) else 0
  have hc3 : ∀ σ, c σ 3 = 0 := fun σ => by
    simp only [c, dif_neg (show ¬ ((3 : Fin 4) : ℕ) < 3 by decide)]
  have hcj : ∀ σ (j : Fin 3), c σ (Fin.castSucc j) = ((m j : ℝ) - (if σ j then 1 else 0)) * (2 * a k) :=
    fun σ j => by simp only [c, dif_pos (show ((Fin.castSucc j : Fin 4) : ℕ) < 3 from j.isLt)]; rfl
  have hpc : ∀ σ, p - c σ ∈ halfSpace := fun σ => by
    show (0:ℝ) < (p - c σ) 3; rw [Pi.sub_apply, hc3, sub_zero]; exact hp.1
  -- near `p` the lift is `F (q - c σ)`, and `σ j = true` only at seam coordinates of `p`
  have hnear : ∀ᶠ q in 𝓝 p, ∃ σ : Fin 3 → Bool, (∀ j, σ j = true → e k (p (Fin.castSucc j)) = -a k) ∧
      lift k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F)) q = F (q - c σ) := by
    filter_upwards [Metric.ball_mem_nhds p hη0p, Slab_open.mem_nhds hp] with q hq hqS
    rw [lift_ext_eq k F hqS]
    have hqj : ∀ j : Fin 3, |q (Fin.castSucc j) - p (Fin.castSucc j)| < η j := fun j =>
      lt_of_le_of_lt (hco _ q) (lt_of_lt_of_le hq (hη0le _))
    have h2a : (0:ℝ) < 2 * a k := by have := a_pos k; linarith
    refine ⟨fun j => decide (e k (q (Fin.castSucc j)) ≠ q (Fin.castSucc j) - m j * (2 * a k)), ?_, ?_⟩
    · intro j hj
      rw [decide_eq_true_iff] at hj
      rcases hloc j _ (hqj j) with h | ⟨hf, _⟩
      · exact absurd h hj
      · exact hf
    · congr 1
      funext i
      by_cases hi : (i : ℕ) < 3
      · have hii : (Fin.castSucc ⟨i, hi⟩ : Fin 4) = i := Fin.ext rfl
        simp only [rho, dif_pos hi, Pi.sub_apply, c]
        rcases hloc ⟨i, hi⟩ _ (hqj ⟨i, hi⟩) with h | ⟨_, h⟩
        · rw [hii] at h
          simp only [h, hii]
          simp
        · have hne : q (Fin.castSucc ⟨i, hi⟩) - ((m ⟨i, hi⟩ : ℝ) - 1) * (2 * a k) ≠
              q (Fin.castSucc ⟨i, hi⟩) - (m ⟨i, hi⟩ : ℝ) * (2 * a k) := by
            intro heq; nlinarith
          rw [hii] at h hne
          simp only [h, hii, decide_eq_true hne]
          simp
      · have hi3 : i = 3 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
        subst hi3
        simp only [rho, Pi.sub_apply, c, dif_neg (show ¬ ((3 : Fin 4) : ℕ) < 3 by decide), sub_zero]
  by_cases hB : ∃ j : Fin 3, e k (p (Fin.castSucc j)) = -a k
  · -- seam case: every shifted base point is a face point, the lift is o(|q - p|)
    obtain ⟨j0, hj0⟩ := hB
    have hface : ∀ σ, p - c σ ∉ Q0box k := fun σ hQ => by
      have h1 := hQ.1 j0
      rw [Pi.sub_apply, hcj] at h1
      have hm0 := hm j0
      rw [hj0] at hm0
      cases hσ : σ j0 <;> simp only [hσ, Bool.false_eq_true, if_false, if_true] at h1 <;> nlinarith [h1.1, h1.2]
    have hg : ∀ σ, HasFDerivAt (fun q : Point => F (q - c σ))
        (0 : Point →L[ℝ] KWA1BackgroundInteraction.State) p := fun σ => by
      have hd := (hF.differentiableAt (halfSpace_open.mem_nhds (hpc σ))).hasFDerivAt
      rw [(face_lemma k F hF h0 (hpc σ) (hface σ)).2] at hd
      exact (hd.comp p ((hasFDerivAt_id p).sub_const (c σ))).congr_fderiv (ContinuousLinearMap.zero_comp _)
    have hrho : rho k p = p - c (fun _ => false) := by
      funext i
      by_cases hi : (i : ℕ) < 3
      · have hii : (Fin.castSucc ⟨i, hi⟩ : Fin 4) = i := Fin.ext rfl
        simp only [rho, dif_pos hi, Pi.sub_apply, c]
        rw [hm, hii]; simp
      · have hi3 : i = 3 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
        subst hi3
        simp only [rho, Pi.sub_apply, c, dif_neg (show ¬ ((3 : Fin 4) : ℕ) < 3 by decide), sub_zero]
    have hlp : lift k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F)) p = 0 := by
      rw [lift_ext_eq k F hp, hrho]
      exact (face_lemma k F hF h0 (hpc (fun _ => false)) (hface (fun _ => false))).1
    refine HasFDerivAt.differentiableAt (f' := (0 : Point →L[ℝ] KWA1BackgroundInteraction.State)) ?_
    refine hasFDerivAtFilter_iff_isLittleO.2 ?_
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hall : ∀ᶠ q in 𝓝 p, ∀ σ : Fin 3 → Bool,
        ‖F (q - c σ) - F (p - c σ) - (0 : Point →L[ℝ] KWA1BackgroundInteraction.State) (q - p)‖ ≤
          ε * ‖q - p‖ := by
      rw [Filter.eventually_all]
      intro σ
      exact (Asymptotics.isLittleO_iff.1 (hasFDerivAtFilter_iff_isLittleO.1 (hg σ))) hε
    filter_upwards [hall, hnear] with q hq hq'
    obtain ⟨σ, -, hσ⟩ := hq'
    rw [hσ, hlp]
    have h := hq σ
    rw [(face_lemma k F hF h0 (hpc σ) (hface σ)).1] at h
    exact h
  · -- interior case: a single translate of `F` near `p`
    push_neg at hB
    have hT : DifferentiableAt ℝ (fun q : Point => F (q - c (fun _ => false))) p :=
      (hF.differentiableAt (halfSpace_open.mem_nhds (hpc (fun _ => false)))).comp p
        (differentiableAt_id.sub_const _)
    refine hT.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with q hq
    obtain ⟨σ, hσf, hσ⟩ := hq
    have hσ0 : σ = fun _ => false := by
      funext j
      cases h : σ j
      · rfl
      · exact absurd (hσf j h) (hB j)
    rw [hσ, hσ0]

/-- The plain support binder gives the vanishing hypothesis of `diff_lift_plain`. -/
theorem zero_off_box {k : ℕ} {Om : Set Point} (hOm : Om ⊆ Q0box k) {F : StateField}
    (hs : SupportedInHalfSpace Om F) : ∀ z ∈ halfSpace, z ∉ Q0box k → F z = 0 :=
  fun z hz hzQ => hs z hz (fun hzOm => hzQ (hOm hzOm))

/-- (b)-shape, plain binder: `ExtSeam268` from `∀ n < N, Om n ⊆ Q0box k` alone (no `BProp268`). -/
theorem extSeam_of_box (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Om : ℕ → Set Point) (N : ℕ) (hOm : ∀ n < N, Om n ⊆ Q0box k) :
    KWRGainAt304.ExtSeam268 k Lm Gm lam Om N :=
  fun n hn w hw => diff_lift_plain k _
    (hw.1.differentiableOn (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
    (zero_off_box (hOm n hn) hw.2.1)

/-- PRIMARY (i) (a): `BProp268` and the plain support binder give `ExtXlamS` (Rebind288.lean:25). -/
theorem extXlamS_of_box (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Om : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Om N) (hOm : ∀ n < N, Om n ⊆ Q0box k) :
    KWHORD288.ExtXlamS k Lm Gm lam Om N :=
  fun n hn w hw => ⟨extSeam_of_box k Lm Gm lam Om N hOm n hn w hw, hb.1 n hn w hw⟩

/-- Consumer form (288): `BPropS` from `BProp268` and the plain binder, through accepted `bpropS_of`. -/
theorem bpropS_of_box (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Om : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Om N) (hOm : ∀ n < N, Om n ⊆ Q0box k) :
    KWHORD288.BPropS k Lm Gm lam Om N :=
  KWHORD288.bpropS_of k Lm Gm lam Om N hb (extXlamS_of_box k Lm Gm lam Om N hb hOm)

end KWExtXlamS329
