import Input3CutEnergyModes
import Input3CutTrueOperator
open Set Filter KWMW268 KWMW272 KWOneSided419 KWL0321 GmOffDiagSym159
open Input3OriginalProjectors (band)
open Input3AllPeriodSeparation (profile Label)
open Input3AllPeriod (generator branch)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

private theorem pairing_const (w : ℝ → Fin 24 → ℂ) (k : ℕ) (n : Label)
    (d : ∀ t∈band, HasDerivAt w ((generator k n t).mulVec (w t)) t)
    (side : Bool) (y : ℝ) (i : Fin 24) :
    ∃ c : ℂ, ∀ t∈band, (branch side k n y t).mulVec (w t) i = c := by
  have h (t : ℝ) (ht : t∈band) : HasDerivAt (fun s => (branch side k n y s).mulVec (w s) i) 0 t := by
    have H := Input3SourceHeight.mulVec_product (branch side k n y) (generator k n t)
      (Input3AllPeriod.source_deriv side k n y ht.1) w _ (hasDerivAt_pi.mp (d t ht)) i
    simpa only [sub_self,Matrix.mulVec_zero,Pi.zero_apply] using H
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h t ht).deriv)

/-- A common sequence with vanishing renormalized mass eliminates the incoming
branch. No upper trace or state bound is used at either end. -/
theorem propagate {k : ℕ} {n : Label} {w : ℝ → Fin 24 → ℂ}
    (d : ∀ t∈band, HasDerivAt w ((generator k n t).mulVec (w t)) t)
    {s : ℕ → ℝ} (hs : ∀ j, s j∈band) (hz : Tendsto s atTop (𝓝[>] 0))
    (hf : Tendsto (fun j => ((s j:ℝ):ℂ) • w (s j)) atTop (𝓝 0))
    {y b : ℝ} (hy : y∈band) (hb : b∈band) :
    w y = -(branch false k n y b).mulVec (w b) := by
  obtain ⟨D,hD⟩ := Input3WeightedUniqueness.branch_floor k n hy
  have hsmall := hz.eventually hD
  funext i
  obtain ⟨lo,hlo⟩ := pairing_const w k n d true y i
  obtain ⟨up,hup⟩ := pairing_const w k n d false y i
  have hzero (l : Fin 24) : Tendsto (fun j => branch true k n y (s j) i l*w (s j) l) atTop (𝓝 0) := by
    have hf' : Tendsto (fun j => ((s j:ℝ):ℂ)*w (s j) l) atTop (𝓝 0) := tendsto_pi_nhds.mp hf l
    have hd : ∀ᶠ j in atTop, ‖branch true k n y (s j) i l/(s j:ℂ)‖≤D := by
      filter_upwards [hsmall] with j hj
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs j).1,div_le_iff₀ (hs j).1]
      exact hj i l
    apply (hf'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le hd)).congr'
    apply Eventually.of_forall
    intro j
    field_simp [Complex.ofReal_ne_zero.mpr (hs j).1.ne']
    ring
  have h0 : Tendsto (fun j => (branch true k n y (s j)).mulVec (w (s j)) i) atTop (𝓝 0) := by
    simpa [Matrix.mulVec,dotProduct] using tendsto_finset_sum Finset.univ (fun l _ => hzero l)
  have l0 : lo=0 := tendsto_nhds_unique tendsto_const_nhds
    (h0.congr' (Eventually.of_forall fun j => hlo (s j) (hs j)))
  have e := congrArg (fun B : M24 => B.mulVec (w y) i) (Input3AllPeriod.jump k n y hy.1)
  simp only [Matrix.sub_mulVec,Pi.sub_apply,Matrix.one_mulVec] at e
  rw [hlo y hy,l0,hup y hy,zero_sub] at e
  change w y i = -((branch false k n y b).mulVec (w b) i)
  rw [hup b hb,e]

/-- Every true original integral-energy homogeneous field is reconstructed
mode-by-mode throughout the slab from one arbitrary positive interior slice. -/
theorem true_propagation (hIR : ImpCutRegStatements773.InteriorRegularity4) {k : ℕ} {lam : ℝ}
    (hl : -1≤lam) (hh : lam<1) {u : MState k} (hu : u∈KsetS1 k (PhysLm0 k) lam)
    (n : Label) {y b : ℝ} (hy : y∈band) (hb : b∈band) :
    profile k (lift k u) y n =
      -(branch false k n y b).mulVec (profile k (lift k u) b n) := by
  obtain ⟨s,hs,hz,hf⟩ := good_radii hl hu.1
  exact propagate (fun _ ht => true_ode hIR hh hu n ht)
    (fun j => ⟨(hs j).1,by linarith [(hs j).2]⟩) hz (hf n) hy hb

end Input3CutEnergy
