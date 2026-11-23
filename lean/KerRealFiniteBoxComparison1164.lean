import KerRealHarmonicSideBarrier1162
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff BigOperators Topology
namespace KerRealFiniteBoxComparison1164
open KerRealFiniteBoxMaximum1158 KerRealHarmonicSideBarrier1162

theorem second_sub1164 {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) f a)
    (hg : ContDiffAt ℝ (2 : WithTop ℕ∞) g a) :
    deriv (deriv (fun t => f t - g t)) a =
      deriv (deriv f) a - deriv (deriv g) a := by
  obtain ⟨hf1, hf2⟩ := slice_regular hf
  obtain ⟨hg1, hg2⟩ := slice_regular hg
  have he : deriv (fun t => f t - g t) =ᶠ[𝓝 a]
      (fun t => deriv f t - deriv g t) := by
    filter_upwards [hf1, hg1] with t ht hu
    exact deriv_sub ht hu
  exact ((hf2.hasDerivAt.sub hg2.hasDerivAt).congr_of_eventuallyEq he).deriv

theorem second_height1164 (a : ℝ) (z : Fin 3 → ℝ) (j : Fin 3) :
    deriv (deriv (fun t : ℝ => a * (Function.update z j t) 2)) (z j) = 0 := by
  by_cases hj : j = 2
  · subst j
    simp only [Function.update_same]
    have he : deriv (fun t : ℝ => a * t) = fun _ => a := by
      funext t
      simpa using ((hasDerivAt_id t).const_mul a).deriv
    rw [he, deriv_const]
  · have he : (fun t : ℝ => a * (Function.update z j t) 2) =
        fun _ => a * z 2 := by
      funext t
      simp [Function.update, Ne.symm hj]
    rw [he]
    simp

theorem difference_laplacian1164 (a : ℝ) (h b : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ)
    (hh : ContDiffAt ℝ (2 : WithTop ℕ∞) h z)
    (hb : ContDiffAt ℝ (2 : WithTop ℕ∞) b z) :
    (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      h (Function.update z j t) - a * (Function.update z j t) 2 -
        b (Function.update z j t))) (z j)) =
      (∑ j : Fin 3, deriv (deriv (fun t : ℝ => h (Function.update z j t))) (z j)) -
      (∑ j : Fin 3, deriv (deriv (fun t : ℝ => b (Function.update z j t))) (z j)) := by
  have hs (j : Fin 3) :
      deriv (deriv (fun t : ℝ => h (Function.update z j t) -
        a * (Function.update z j t) 2 - b (Function.update z j t))) (z j) =
      deriv (deriv (fun t : ℝ => h (Function.update z j t))) (z j) -
      deriv (deriv (fun t : ℝ => b (Function.update z j t))) (z j) := by
    have hu := (contDiff_update (𝕜 := ℝ) (2 : WithTop ℕ∞) z j).contDiffAt (x := z j)
    have hh' : ContDiffAt ℝ (2 : WithTop ℕ∞) h (Function.update z j (z j)) := by simpa using hh
    have hb' : ContDiffAt ℝ (2 : WithTop ℕ∞) b (Function.update z j (z j)) := by simpa using hb
    have hhs : ContDiffAt ℝ (2 : WithTop ℕ∞)
        (fun t => h (Function.update z j t)) (z j) := hh'.comp (z j) hu
    have hbs : ContDiffAt ℝ (2 : WithTop ℕ∞)
        (fun t => b (Function.update z j t)) (z j) := hb'.comp (z j) hu
    have hlin : ContDiffAt ℝ (2 : WithTop ℕ∞)
        (fun t : ℝ => a * (Function.update z j t) 2) (z j) :=
      contDiffAt_const.mul ((contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt.comp (z j) hu)
    rw [second_sub1164 (hhs.sub hlin) hbs, second_sub1164 hhs hlin,
      second_height1164, sub_zero]
  simp_rw [hs]
  exact Finset.sum_sub_distrib

theorem six_faces1164 (R Y : ℝ) (z : Fin 3 → ℝ)
    (hz : z ∈ box R Y) (hn : z ∉ inside R Y) :
    z 2 = 0 ∨ z 2 = Y ∨ z 0 = -R ∨ z 0 = R ∨ z 1 = -R ∨ z 1 = R := by
  rcases hz with ⟨⟨h0l,h0r⟩,⟨h1l,h1r⟩,⟨h2l,h2r⟩⟩
  by_contra hf
  push_neg at hf
  exact hn ⟨⟨lt_of_le_of_ne h0l (Ne.symm hf.2.2.1), lt_of_le_of_ne h0r hf.2.2.2.1⟩,
    ⟨lt_of_le_of_ne h1l (Ne.symm hf.2.2.2.2.1), lt_of_le_of_ne h1r hf.2.2.2.2.2⟩,
    ⟨lt_of_le_of_ne h2l (Ne.symm hf.1), lt_of_le_of_ne h2r hf.2.1⟩⟩

theorem finite_box_barrier_comparison1164
    (R Y a M : ℝ) (hR : 0 < R) (hY : 0 < Y)
    (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : (Fin 3 → ℝ) → ℝ)
    (hc : ContinuousOn h (box R Y))
    (hd : ContDiffOn ℝ (2 : WithTop ℕ∞) h (inside R Y))
    (hl : ∀ z ∈ inside R Y, 0 ≤ ∑ j : Fin 3,
      deriv (deriv (fun t : ℝ => h (Function.update z j t))) (z j))
    (hfloor : ∀ z ∈ box R Y, z 2 = 0 → h z = 0)
    (hslab : ∀ z ∈ box R Y, h z ≤ M)
    (hceil : ∀ z ∈ box R Y, z 2 = Y → h z ≤ a * Y) :
    ∀ z ∈ box R Y, h z ≤ a * z 2 + sideBarrier1162 R Y M z := by
  obtain ⟨hbs, hbl, hbn, hside⟩ := harmonic_side_barrier1162 R Y M hR hY hM
  have hlin : ContDiff ℝ (2 : WithTop ℕ∞) (fun z : Fin 3 → ℝ => a * z 2) :=
    contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Fin 3))
  have hbs2 : ContDiff ℝ (2 : WithTop ℕ∞) (sideBarrier1162 R Y M) :=
    hbs.of_le (by
      change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  let w : (Fin 3 → ℝ) → ℝ := fun z => h z - a * z 2 - sideBarrier1162 R Y M z
  have hwc : ContinuousOn w (box R Y) :=
    (hc.sub hlin.continuous.continuousOn).sub hbs.continuous.continuousOn
  have hwd : ContDiffOn ℝ (2 : WithTop ℕ∞) w (inside R Y) :=
    (hd.sub hlin.contDiffOn).sub hbs2.contDiffOn
  have hwl : ∀ z ∈ inside R Y, 0 ≤ ∑ j : Fin 3,
      deriv (deriv (fun t : ℝ => w (Function.update z j t))) (z j) := by
    intro z hz
    have hhz := hd.contDiffAt ((inside_open R Y).mem_nhds hz)
    change 0 ≤ ∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      h (Function.update z j t) - a * (Function.update z j t) 2 -
        sideBarrier1162 R Y M (Function.update z j t))) (z j)
    rw [difference_laplacian1164 a h (sideBarrier1162 R Y M) z hhz hbs2.contDiffAt,
      hbl z, sub_zero]
    exact hl z hz
  have hwb : ∀ z ∈ box R Y, z ∉ inside R Y → w z ≤ 0 := by
    intro z hz hn
    have hb := hbn z hz
    have haz : 0 ≤ a * z 2 := mul_nonneg ha hz.2.2.1
    change h z - a * z 2 - sideBarrier1162 R Y M z ≤ 0
    rcases six_faces1164 R Y z hz hn with hf | hf | hf | hf | hf | hf
    · rw [hfloor z hz hf, hf]; nlinarith
    · have hh := hceil z hz hf
      rw [hf]; linarith
    · have hs := hside z hz (Or.inl hf); have hh := hslab z hz; linarith
    · have hs := hside z hz (Or.inr (Or.inl hf)); have hh := hslab z hz; linarith
    · have hs := hside z hz (Or.inr (Or.inr (Or.inl hf))); have hh := hslab z hz; linarith
    · have hs := hside z hz (Or.inr (Or.inr (Or.inr hf))); have hh := hslab z hz; linarith
  have hm := finite_box_maximum R Y hR hY w hwc hwd hwl hwb
  intro z hz
  have hh := hm z hz
  change h z - a * z 2 - sideBarrier1162 R Y M z ≤ 0 at hh
  linarith
end KerRealFiniteBoxComparison1164
