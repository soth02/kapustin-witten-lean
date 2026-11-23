import Review268
/-! Job 276: ORDINARY-HGL-D268-Lean. On the concrete carriers `D268 k Lm Gm` (review 268 accepted_scope), the
consumer predicate `KWFinal233.GLAt` follows from the 191 (d) seam `SeamProp268`, the local realization
`KWMW268C.realize_local` and support of every `Ω n` (n < N) in the chart cube `Q0box k`, per datum `k`.
`Lm`, `Gm` stay binders; no binder mentions the KW datum `d` (no `ValidData d` / `ScalarData d` guard). -/
noncomputable section
open Set
open scoped Classical

namespace KWHGL276
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

/-- Support step: `T (ext (cut f)) = f` on the half-space once `f` vanishes on the half-space off `Q0box k`. -/
theorem support_step (k : ℕ) (f : StateField)
    (hf : ∀ p ∈ halfSpace, p ∉ Q0box k → f p = 0) (p : Point) (hp : p ∈ halfSpace) :
    T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) f)) p = f p := by
  by_cases hq : p ∈ Q0box k
  · rw [KWMW268C.realize_local k _ p hq]
    simp [KWReal196.cutR, if_pos hp]
  · rw [show T268 k _ p = 0 from TV_off k _ hq]
    exact (hf p hp hq).symm

/-- `R1t` at `D268` expands as `T ext - T Gm Lm ext`. -/
theorem r1t_D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (u : StateField) :
    KWMW248.R1t (D268 k Lm Gm) u = T268 k (ext268 k u) - T268 k (Gm (Lm (ext268 k u))) := by
  simp [KWMW248.R1t, KWMW248.R1m, D268, map_sub]

/-- hGL on D268: `GLAt` at the bound maps from `SeamProp268` and `Ω n ⊆ Q0box k` for `n < N`. -/
theorem hgl_D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hsupp : ∀ n < N, Ω n ⊆ Q0box k)
    (hseam : SeamProp268 k Lm Gm lam Ω N) :
    KWFinal233.GLAt lam Ω N (KWMW248.Gt (D268 k Lm Gm)) (KWMW248.R1t (D268 k Lm Gm)) := by
  intro n hn w hw p hp
  have hs : extS268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ))
        (KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference w)) =
      Lm (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) := hseam n hn w hw
  have hf : ∀ q ∈ halfSpace, q ∉ Q0box k → correctionValue w q = 0 :=
    fun q hq hq' => hw.2.1 q hq (fun hO => hq' (hsupp n hn hO))
  show T268 k (Gm (extS268 k _)) p = correctionValue w p - KWMW248.R1t (D268 k Lm Gm) _ p
  rw [hs, r1t_D268, Pi.sub_apply, support_step k _ hf p hp]
  abel

/-- C1 consumer seam: `CarrierResiduals` with its `GLAt` conjunct replaced by support + seam. -/
def CarrierResidualsSeam : Prop :=
  ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
    IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
      ∃ (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k),
        (∀ n < N, Ω n ⊆ Q0box k) ∧ SeamProp268 k Lm Gm (-1 + nu/2) Ω N ∧
        ∃ A B : (Point → ℝ) → ℕ → ℝ → Source → StateField,
          ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
            KWFinal233.SplitAt (-1 + nu/2) Ω N (KWMW248.Gt (D268 k Lm Gm)) χ (A χ) (B χ) ∧
            KWFinal233.HalfAt (-1 + nu/2) Ω N (A χ) ∧ KWFinal233.HalfAt (-1 + nu/2) Ω N (B χ) ∧
            KWFinal233.RGainAt (-1 + nu/2) Ω N (KWMW248.R1t (D268 k Lm Gm)) χ

theorem carrierResiduals_of_seam (h : CarrierResidualsSeam) : CarrierResiduals :=
  fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Lm, Gm, hsupp, hseam, hrest⟩ := h nu h0 h1 Qstar hQ Ω N hP1 hP2
    exact ⟨k, Lm, Gm, hgl_D268 k Lm Gm _ Ω N hsupp hseam, hrest⟩

/-- C1: into `hORD_of_carriers` (Carriers268.lean:149) and hence the `hORD` shape of `hORD233`. -/
theorem hORD_of_seam (h : CarrierResidualsSeam) : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  hORD_of_carriers (carrierResiduals_of_seam h)

end KWHGL276

namespace KWHGL276Controls
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268W KWHGL276

/-- C2 mutant family: `Ω' n = {0 < y}` leaves every chart cube. -/
def OmegaOut (_n : ℕ) : Set Point := {p | 0 < p 3}

theorem omegaOut_leaves (k : ℕ) : ¬ (OmegaOut 0 ⊆ Q0box k) := fun h => by
  have := (h (show p5 ∈ OmegaOut 0 by show (0:ℝ) < p5 3; rw [p5_3]; norm_num)).2.2
  rw [p5_3] at this; norm_num at this

/-- C2 (seam-level, compiled negation): with the support taken from `Ω' 0 = OmegaOut 0` instead of `Q0box k`,
the support step fails: a constant field is not reproduced at the height-5 point. -/
theorem c2_support_step_fails (k : ℕ) :
    ¬ (∀ f : StateField, (∀ p ∈ halfSpace, p ∉ OmegaOut 0 → f p = 0) →
        ∀ p ∈ halfSpace, T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) f)) p = f p) := by
  intro h
  obtain ⟨s, hs⟩ := exists_ne (0 : KWA1BackgroundInteraction.State)
  have hp : p5 ∈ halfSpace := by show (0:ℝ) < p5 3; rw [p5_3]; norm_num
  have e := h (fun _ => s) (fun q hq hq' => absurd hq hq') p5 hp
  have hoff : p5 ∉ Q0box k := fun hq => by linarith [hq.2.2, p5_3]
  rw [show T268 k _ p5 = 0 from TV_off k _ hoff] at e
  exact hs e.symm

/-- Operator-swap mutant of `support_step` (`f ↦ -f` on the right): refuted at a cube point. -/
noncomputable def pin1 : Point := fun i => if i = 3 then 1 else 0

theorem pin1_box (k : ℕ) : pin1 ∈ Q0box k := by
  have ha := a_ge k
  refine ⟨fun j => ?_, by simp [pin1], by simp [pin1]⟩
  fin_cases j <;> simp [pin1] <;> linarith

theorem swap_support_step_fails (k : ℕ) :
    ¬ (∀ f : StateField, (∀ p ∈ halfSpace, p ∉ Q0box k → f p = 0) →
        ∀ p ∈ halfSpace, T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) f)) p = - f p) := by
  intro h
  obtain ⟨s, hs⟩ := exists_ne (0 : KWA1BackgroundInteraction.State)
  let f : StateField := fun p => if p ∈ Q0box k then s else 0
  have hf : ∀ p ∈ halfSpace, p ∉ Q0box k → f p = 0 := fun p _ hq => by simp [f, hq]
  have hp : pin1 ∈ halfSpace := by show (0:ℝ) < pin1 3; simp [pin1]
  have e := h f hf pin1 hp
  rw [support_step k f hf pin1 hp] at e
  have : f pin1 = s := by simp [f, pin1_box k]
  rw [this] at e
  have h2 : (2 : ℝ) • s = 0 := by rw [two_smul]; nth_rw 1 [e]; exact neg_add_cancel s
  exact hs ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Operator-swap mutant of `hgl_D268` (`cv - R1t` swapped to `cv + R1t`), conclusion level, at the review-268
datum (`k = 0`, `Lm = Gm = 0`, `Ω = Omega264`, `N = 1`): refuted by the witness `wit` at `c0`. -/
theorem swap_hgl_fails (lam : ℝ) :
    ¬ (∀ n < 1, ∀ w : Correction, OrdinaryDomainData (Omega264 n) lam w →
      EqOn (KWMW248.Gt (D268 0 0 0) (KWReal196.cutR halfSpace (fun _ => (1 : ℝ))
          (KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference w)))
        (fun p => correctionValue w p + KWMW248.R1t (D268 0 0 0)
          (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) p) halfSpace) := by
  intro h
  have hG : KWMW248.Gt (D268 0 0 0) = 0 := by
    show (T268 0).comp ((0 : MSource 0 →ₗ[ℝ] MState 0).comp (extS268 0)) = 0
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  set X := correctionValue wit c0 with hX
  set Rv := KWMW248.R1t (D268 0 0 0) (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue wit)) c0 with hRv
  have e1 : KWMW248.Gt (D268 0 0 0) (KWReal196.cutR halfSpace (fun _ => (1 : ℝ))
      (KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference wit)) c0 = X - Rv :=
    KWMW268Review.gl268_zero lam 0 Nat.one_pos wit (wit_domainData lam) c0_half
  have e2 : KWMW248.Gt (D268 0 0 0) (KWReal196.cutR halfSpace (fun _ => (1 : ℝ))
      (KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference wit)) c0 = X + Rv :=
    h 0 Nat.one_pos wit (wit_domainData lam) c0_half
  rw [hG, LinearMap.zero_apply, Pi.zero_apply] at e1 e2
  have h2 : (2 : ℝ) • X = 0 := by
    rw [two_smul]
    calc X + X = (X - Rv) + (X + Rv) := by abel
      _ = 0 := by rw [← e1, ← e2, add_zero]
  exact wit_nonzero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Non-vacuity (support binder): 264's datum family lies in `Q0box 0` for every `n`. -/
theorem nonvac_support : ∀ n < 1, Omega264 n ⊆ Q0box 0 :=
  fun _ _ _ hp => KWMW268Review.omega_in_box hp

/-- Non-vacuity (branch_live): the support step is used at a nonzero value (`wit` at `c0`). -/
theorem branch_live (lam : ℝ) :
    T268 0 (ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue wit))) c0 ≠ 0 := by
  rw [support_step 0 _ (fun q hq hq' => (wit_domainData lam).2.1 q hq
      (fun hO => hq' (KWMW268Review.omega_in_box hO))) c0 c0_half]
  exact wit_nonzero

end KWHGL276Controls

#print axioms KWHGL276.support_step
#print axioms KWHGL276.r1t_D268
#print axioms KWHGL276.hgl_D268
#print axioms KWHGL276.carrierResiduals_of_seam
#print axioms KWHGL276.hORD_of_seam
#print axioms KWHGL276Controls.omegaOut_leaves
#print axioms KWHGL276Controls.c2_support_step_fails
#print axioms KWHGL276Controls.swap_support_step_fails
#print axioms KWHGL276Controls.swap_hgl_fails
#print axioms KWHGL276Controls.nonvac_support
#print axioms KWHGL276Controls.branch_live

