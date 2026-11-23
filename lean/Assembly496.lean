import BallTransport482
import Scale454
import Laplacian490
import Final484
import Join439
set_option autoImplicit false
noncomputable section
namespace KWAssembly496
open KWCoordinateLaplacian KWNamed454 KWIdent482 KWAssembly474 KWP7Ball459
open KWEnergyStepC3AK083N361 KWEnergyStepC3PtDiff402 KWEnergyStepC3PT392Bridge416

theorem rescaled_lap_bound (d : KWTargetApproximation.Data) (j : Fin 2) (dp eta : ℝ)
    (ha : 0 < d.a) (hS : KWMinimumTarget.ScalarData d) (hdp : 0 < dp)
    (hdpa : dp ≤ d.a/4) (heta : 0 ≤ eta) (hguard : eta+2*dp/d.a ≤ 1/2)
    (hF : FBound d j (2*dp) eta) (q : Point) (hy : 0 < q.2.2)
    (hR : Rp (KWTargetApproximation.center d j) q < dp) :
    ∀ z ∈ Metric.closedBall (0 : Space) 1,
      |lap (rescale (hKnot d j) q (q.2.2/4) ∘ coords) z| ≤
        (6*(eta+2*dp/d.a)+7*(5/4)*(Rp (KWTargetApproximation.center d j) q/(2*d.a)))/9 := by
  intro z hz
  have hn : KWNamed454.enorm (coords z) ≤ 1 := by rw [enorm_coords]; simpa using hz
  obtain ⟨hslo, hspos, hsR, hsdp⟩ := ball_geometry (KWTargetApproximation.center d j) dp q (coords z) hy hR hn
  let s : Point := (q.1+(q.2.2/4)*(coords z).1,
    q.2.1+(q.2.2/4)*(coords z).2.1,q.2.2+(q.2.2/4)*(coords z).2.2)
  have hc0 := hKnot_C0_474 d j dp eta ha hS hdp hdpa heta hguard hF s hspos hsdp
  have hp6 := KWKnotFrame484Closed.p6Knot_all_uncond d ha hS j dp eta hdp hdpa heta hguard hF s hspos hsdp
  have hopen : IsOpen KWMinimumTarget.scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have hreg := KWKnotFrame484.sliceRegular_of_C2
    ((hKnot_contDiffOn474 d j ha hS.1).contDiffAt (hopen.mem_nhds hspos))
  obtain ⟨U,hU,hsub,hc2⟩ := rescale_hKnot_C2_474 d j ha hS.1 q hy
  have hident := KWIdent490.lap_ident (rescale (hKnot d j) q (q.2.2/4)) (coords z) U hU (hsub hn) hc2
  rw [vec_coords] at hident
  rw [hident, laplacian_rescale474 _ _ _ _ hreg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hradius : 7*Rp (KWTargetApproximation.center d j) s/(2*d.a) ≤
      7*(5/4)*(Rp (KWTargetApproximation.center d j) q/(2*d.a)) := by
    calc
      _ ≤ (7*((5/4)*Rp (KWTargetApproximation.center d j) q))/(2*d.a) :=
        div_le_div_of_nonneg_right (by nlinarith [hsR]) (by positivity)
      _ = _ := by ring
  have hb : s.2.2^2 * |laplacian (hKnot d j) s| ≤
      6*(eta+2*dp/d.a)+7*(5/4)*(Rp (KWTargetApproximation.center d j) q/(2*d.a)) := by
    linarith
  have hsq : 9*(q.2.2/4)^2 ≤ s.2.2^2 := by
    dsimp [s] at *
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hsq (abs_nonneg (laplacian (hKnot d j) s))
  change (q.2.2/4)^2 * |laplacian (hKnot d j) s| ≤ _
  linarith

theorem p7GradE_of_ball_p6 (hBall : P7BallProp) (d : KWTargetApproximation.Data) :
    P7GradE d := by
  intro ha hS j dp eta hdp hdpa heta hguard hF q hy hR
  let E := eta+2*dp/d.a
  let L := (6*E+7*(5/4)*(Rp (KWTargetApproximation.center d j) q/(2*d.a)))/9
  have hC2 := C2_space _ (rescale_hKnot_C2_474 d j ha hS.1 q hy)
  have hC0 := rescale_C0_space d j dp eta ha hS hdp hdpa heta hguard hF q hy hR
  have hLap := rescaled_lap_bound d j dp eta ha hS hdp hdpa heta hguard hF q hy hR
  have hEn : 0 ≤ E := by dsimp [E]; positivity
  have hRn : 0 ≤ Rp (KWTargetApproximation.center d j) q := by rw [Rp_eq]; positivity
  have hLn : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨V,hV,hsubV,hcdV⟩ := hC2
  have hData : BallData (rescale (hKnot d j) q (q.2.2/4) ∘ coords) 0 1 E L :=
    ⟨V,hV,hsubV,hcdV,hEn,hLn,hC0,hLap⟩
  have hb := hBall _ E L hData
  obtain ⟨U,hU,hsub,hcd⟩ := rescale_hKnot_C2_474 d j ha hS.1 q hy
  have hn0 : KWNamed454.enorm (0,0,0) ≤ 1 := by norm_num [KWNamed454.enorm]
  have hid := egrad_ident _ (0,0,0) U hU (hsub hn0) hcd
  have hv0 : vec (0,0,0) = (0 : Space) := by ext i; fin_cases i <;> rfl
  rw [hv0] at hid
  rw [hid] at hb
  have hopen : IsOpen KWMinimumTarget.scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have hc := (hKnot_contDiffOn474 d j ha hS.1).contDiffAt (hopen.mem_nhds hy)
  have hx := (hc.comp q.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))).differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hw := (hc.comp q.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hy' := (hc.comp q.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [egrad_rescale _ _ _ (by positivity) hx hw hy', egrad_hKnot] at hb
  apply t4_actual d j dp eta L q ha hdp heta (le_refl _)
  dsimp [E] at hb
  nlinarith [hb]

theorem P_knot_of_ball_F405 (hBall : P7BallProp) (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ KWEnergyStepC3F012Drop420.F405 d M)
    (h5 : T5Higgs d) : KWEnergyStepC3S10Lean298.P_knot d :=
  KWEnergyStepC3PknotJoin439.P_knot_of_P7GradE_F405 d hd hs hM (p7GradE_of_ball_p6 hBall d) h5

end KWAssembly496
