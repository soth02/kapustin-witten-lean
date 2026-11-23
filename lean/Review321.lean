import LinProof321
/-! Review 306 (review-owned, not part of the submission).
R1: `seam_PhysLm0` with `InCore306` replaced by the hypotheses the consumer context already carries:
`hsupp : ∀ n < N, Ω n ⊆ Q0box k` (CarrierResidualsSeam, HGL276.lean:48) and the P1 clause
`IsOpen (halfSpace \ Ω n)` (Final233.lean:60). No closedness of `Ω n` is used.
R2: the 268 carrier `Xlam k lam` lies in `DomT k`, so `Kset k (PhysLm0 k) lam` reads only formula values. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL0321Rev
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWL0321

theorem seam_PhysLm0_P1 (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hsupp : ∀ n < N, Ω n ⊆ Q0box k) (hopen : ∀ n < N, IsOpen (halfSpace \ Ω n)) :
    SeamProp268 k (PhysLm0 k) Gm lam Ω N := by
  intro n hn w hw
  have hmem := ext_mem_DomT k hw.1
  funext m
  show extS268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (Pstd w)) m =
    PhysLm0 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) m
  rw [PhysLm0, PhysLm_eq pstdLin k hmem]
  have hE : ∀ q ∈ Q0box k, T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) =ᶠ[𝓝 q]
      correctionValue w := fun q hq => T_ext_ev k w hq
  simp only [KWReal196.cutR, LinearMap.coe_mk, AddHom.coe_mk, one_smul] at hE
  simp only [extS268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply, KWReal196.cutR, LinearMap.coe_mk,
    AddHom.coe_mk, one_smul, physT]
  by_cases hq : chart k m ∈ Q0box k
  · have hh : chart k m ∈ halfSpace := hq.2.1
    simp only [if_pos hh, if_pos hq]
    exact (Pstd_local _ _ _ (hE _ hq) (cv_diff hw.1 hh)).symm
  · simp only [if_neg hq]
    by_cases hh : chart k m ∈ halfSpace
    · simp only [if_pos hh]
      have hnot : chart k m ∉ Ω n := fun h => hq (hsupp n hn h)
      have hev : correctionValue w =ᶠ[𝓝 (chart k m)] correctionValue (0 : Correction) := by
        filter_upwards [(hopen n hn).mem_nhds ⟨hh, hnot⟩] with q hq'
        rw [hw.2.1 q hq'.1 hq'.2]; rfl
      have hz0 : DifferentiableAt ℝ (correctionValue (0 : Correction)) (chart k m) := by
        show DifferentiableAt ℝ (fun _ => (0 : KWA1BackgroundInteraction.State)) _
        exact differentiableAt_const _
      rw [Pstd_local w 0 _ hev hz0]
      exact Pstd_zero pstdLin _
    · simp [hh]

theorem Xlam_sub_DomT (k : ℕ) (lam : ℝ) : Xlam k lam ⊆ (DomT k : Set (MState k)) := fun _ hu => hu.1

theorem Kset_formula (k : ℕ) (lam : ℝ) {u : MState k} (hu : u ∈ Kset k (PhysLm0 k) lam) (m : MPt k) :
    physT k (T268 k u) (chart k m) = 0 := by
  rw [← PhysLm_eq pstdLin k (Xlam_sub_DomT k lam hu.1)]
  exact congrFun hu.2 m

end KWL0321Rev
