import FT3351

/-! Job kernel-root-hgrad-gin-r3-repair-lean-351: conjunct 1 of `DELTA347` (299 Step 3 split
`lap (hdiff d) = lap (U d) - lap u2pt` on `0 < q 3`), from `C^2` of `U d` and `u2pt` near `q`
(GInReg337 `U_contDiffOn`, `u2pt_contDiffOn`) and the first-order split (GInReg337 `hdiff_split`).
Then `DELTA347 d` holds under its own guards and 347's `hgrad_of_scalarEnd_delta` becomes GT231-only. -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGIn351
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313 KWHGradGIn337
open KWHGradGIn347

theorem hasDerivAt_update (r : Point) (ax : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update r ax s) (Pi.single ax 1) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  by_cases h : i = ax
  · subst h; simp only [Function.update_self, Pi.single_eq_same]; exact hasDerivAt_id t
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]; exact hasDerivAt_const t _

/-- A coordinate derivative is the Frechet derivative applied to the basis vector. -/
theorem coordDeriv_eq_fderiv (f : Point → ℝ) (r : Point) (ax : Fin 4)
    (hf : DifferentiableAt ℝ f r) :
    KWStaticKWDerivatives.coordDeriv f r ax = fderiv ℝ f r (Pi.single ax 1) := by
  apply coordDeriv_of_hasDerivAt
  have hf' : HasFDerivAt f (fderiv ℝ f r) (Function.update r ax (r ax)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (r ax) (hasDerivAt_update r ax (r ax))

theorem update_mem_eventually (q : Point) (ax : Fin 4) (S : Set Point) (hS : IsOpen S) (hq : q ∈ S) :
    ∀ᶠ s in nhds (q ax), Function.update q ax s ∈ S := by
  have hc : ContinuousAt (fun s : ℝ => Function.update q ax s) (q ax) :=
    ((update_contDiff q ax).continuous).continuousAt
  apply hc.preimage_mem_nhds
  rw [Function.update_eq_self]
  exact hS.mem_nhds hq

/-- On an open set where `f` is `C^2`, every slice of a coordinate derivative is differentiable. -/
theorem slice_coordDeriv_diff (f : Point → ℝ) (S : Set Point) (hS : IsOpen S) (q : Point)
    (hq : q ∈ S) (hf : ContDiffOn ℝ 2 f S) (ax bx : Fin 4) :
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv f r bx) q ax)
      (q ax) := by
  have hg : ContDiffOn ℝ 1 (fun r => fderiv ℝ f r (Pi.single bx 1)) S :=
    (hf.fderiv_of_isOpen hS (by norm_num)).clm_apply contDiffOn_const
  have hgq : DifferentiableAt ℝ (fun r => fderiv ℝ f r (Pi.single bx 1)) (Function.update q ax (q ax)) := by
    rw [Function.update_eq_self]
    exact (hg.contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
  have hcomp : DifferentiableAt ℝ (fun s => fderiv ℝ f (Function.update q ax s) (Pi.single bx 1)) (q ax) :=
    hgq.comp (q ax) ((update_contDiff q ax).differentiable (by norm_num) (q ax))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [update_mem_eventually q ax S hS hq] with s hs
  simp only [KWStaticKWDerivatives.slice]
  exact coordDeriv_eq_fderiv f _ bx
    ((hf.contDiffAt (hS.mem_nhds hs)).differentiableAt (by norm_num))

theorem halfspace_open : IsOpen {r : Point | 0 < r 3} :=
  isOpen_lt continuous_const (continuous_apply 3)

/-- 299 Step 3 split, one axis. -/
theorem lap_term_split (d : Data) (hSD : ScalarData d) (q : Point) (hy : 0 < q 3) (j : Fin 3) :
    KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient (hdiff d) j) j q =
      KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient (U d) j) j q -
      KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient u2pt j) j q := by
  have hU := slice_coordDeriv_diff (U d) _ (sball_open q) q (mem_sball q hy)
    (U_contDiffOn d hSD q hy) j.succ j.succ
  have hu := slice_coordDeriv_diff u2pt _ (sball_open q) q (mem_sball q hy)
    (u2pt_contDiffOn q hy) j.succ j.succ
  show deriv (KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv (hdiff d) r j.succ) q j.succ)
      (q j.succ) =
    deriv (KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv (U d) r j.succ) q j.succ)
      (q j.succ) -
    deriv (KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv u2pt r j.succ) q j.succ)
      (q j.succ)
  rw [← deriv_sub hU hu]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [update_mem_eventually q j.succ _ halfspace_open hy] with s hs
  simp only [KWStaticKWDerivatives.slice]
  exact (hdiff_split d hSD _ hs j).symm

/-- Conjunct 1 of `DELTA347`: the second-order split, guarded by `ScalarData d` (C^2 of `U d`). -/
theorem lap_split (d : Data) (hSD : ScalarData d) (q : Point) (hy : 0 < q 3) :
    lap (hdiff d) q = lap (U d) q - lap u2pt q := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => lap_term_split d hSD q hy j

/-- `DELTA347 d` (GInLap347.lean) for every datum: both conjuncts are now theorems. -/
theorem delta347 (d : Data) : DELTA347 d := fun _ hSD _ q hy => ⟨lap_split d hSD q hy, ft3 q hy⟩

/-- Target export: `HGRAD d` from the three guards and `GT231` only. -/
theorem hgrad_of_scalarEnd_lap (d : Data) (hV : ValidData d) (hSD : ScalarData d)
    (hSE : ScalarEnd d) (hGT : GT231) : HGRAD d :=
  hgrad_of_scalarEnd_delta d hV hSD hSE hGT (delta347 d)

/-- Consumer: `TailDecay d` via 347 `tailDecay_of_scalarEnd_delta` (289 `tailDecay_of_hgrad_core`). -/
theorem tailDecay_of_scalarEnd_lap (d : Data) (hV : ValidData d) (hSD : ScalarData d)
    (hSE : ScalarEnd d) (hGT : GT231) : TailDecay d :=
  tailDecay_of_scalarEnd_delta d hV hSD hSE hGT (delta347 d)

/-- Card (b) at the sibling 338 interface, literally, with no further named Prop. -/
theorem gin338_of_guards (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d) :
    KWHGradAmp338.GIn d :=
  gin338_of_delta d hV hSD hSE (delta347 d)

/-- `LAP337 d` (GInReg337.lean:95-99) discharged under `ValidData d`, `ScalarEnd d`. -/
theorem lap337 (d : Data) (hV : ValidData d) (hSE : ScalarEnd d) : LAP337 d :=
  lap337_of_delta d hV hSE (delta347 d)

end KWHGradGIn351
