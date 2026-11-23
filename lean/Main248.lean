import Model248
import Review238

/-! Job 248 main: `hop` and `hGL` for the defined `R1t`, `Gt` from the typed 181/211 Props. -/
noncomputable section
open Set

namespace KWMW248
open KWTargetPerturbation KWA3OrdinaryParametrix

variable {M MS : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup MS] [Module ℝ MS]

/-- Primary: 181 (a) (`MWHyp`) and 181 (b) (`BProp`) give `hop : RGainOp` for `R1t := T ∘ R1~ ∘ (·)^M`. -/
theorem hop_of_model (D : ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (Xlam K : Set M) (H : ℝ → Set M)
    (ha : MWHyp D lam Xlam K H) (hb : BProp D lam Ω N Xlam H) :
    KWRGain238.RGainOp lam Ω N (R1t D) := by
  intro n hn mu h1 h2 w hw
  have hx := hb.1 n hn w hw
  have hK := ha.1 _ hx
  have hH := ha.2 mu h1 h2 hK
  simpa [R1t] using hb.2 n hn mu h1 h2 _ hH

/-- hGL twin (211): seam + realization give `GLAt` for the defined `Gt`, `R1t` (no bound on `G~`). -/
theorem gl_of_model (D : ModelMaps M MS) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hseam : SeamProp D lam Ω N) (hreal : RealizeProp D) :
    KWFinal233.GLAt lam Ω N (Gt D) (R1t D) := by
  intro n hn w hw p hp
  have hr := hreal (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) p hp
  rw [KWReal196.cutR_apply _ _ _ p hp, one_smul] at hr
  simp only [Gt, R1t, R1m, LinearMap.comp_apply, hseam n hn w hw, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, Pi.sub_apply, hr]
  abel

/-- Consumer: `final238_chi0` with `hop` replaced by the typed 181 (a)/(b) Props and `hGL` by seam + realization;
`R1t`, `Gt` are the defined model maps (no longer free binders). -/
theorem final248 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (D : ModelMaps M MS) (Xlam K : Set M) (H : ℝ → Set M)
    (hseam : SeamProp D (-1 + nu/2) Ω N) (hreal : RealizeProp D)
    (A B : ℕ → ℝ → Source → StateField)
    (hsplit : KWFinal233.SplitAt (-1 + nu/2) Ω N (Gt D) (KWRGain238.chi0 Qstar hQ) A B)
    (hnear : KWFinal233.HalfAt (-1 + nu/2) Ω N A) (hrem : KWFinal233.HalfAt (-1 + nu/2) Ω N B)
    (ha : MWHyp D (-1 + nu/2) Xlam K H) (hb : BProp D (-1 + nu/2) Ω N Xlam H) :
    Nonempty (KWA3OrdinaryIteration.FixedOrdinaryCalculus
      KWA4NahmPhysicalConnection.standardReference (-1 + nu/2) (1/3) Ω N) :=
  KWRGain238.final238_chi0 nu Qstar hQ Ω N hP1 hP2 (Gt D) (R1t D) (gl_of_model D _ Ω N hseam hreal)
    A B hsplit hnear hrem (hop_of_model D _ Ω N Xlam K H ha hb)

end KWMW248

#print axioms KWMW248.hop_of_model
#print axioms KWMW248.gl_of_model
#print axioms KWMW248.final248
