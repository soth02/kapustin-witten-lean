import XprimeU0
import Hmu370
import Hmu396
import FprimeCore255
import Graph545
import Seam272

/-! Literal U1 at k = mu = 0, gamma = 1/3, period 6 and rho(y) = y.
The fibre and Point retain their existing maximum norms. No PDE or norm installation. -/
noncomputable section
set_option autoImplicit false
namespace KWXprimeU1
open Set Filter
open scoped Topology
open KWTargetPerturbation

theorem St_bridge : KWFmu370.St =
    ((Fin 4 → Fin 3 → Real) × (Fin 4 → Fin 3 → Real)) := rfl

noncomputable def RhoD (f : Point → KWFmu370.St) (i : Fin 4) : Point → KWFmu370.St :=
  fun p => p 3 • fderiv Real f p (Pi.single i 1)

noncomputable def atHeight (x : Fin 3 → Real) (y : Real) : Point :=
  fun i => if h : i.val < 3 then x ⟨i.val,h⟩ else y

noncomputable def TraceBC (u : Point → KWFmu370.St) : Prop :=
  ∀ x : Fin 3 → Real,
    Tendsto (fun y : Real => KWXprimeU0.PiPlus (u (atHeight x y)))
      (nhdsWithin (4 : Real) (Ioo 0 4)) (nhds (0 : KWFmu370.St))

noncomputable def XPred (q : KWHmu396.HmuQ 0 0) : Prop :=
  ∃ u : Point → KWFmu370.St,
    ContDiffOn Real 1 u KWMW272.Slab ∧
    KWGraph545.PeriodicInterior 0 u ∧
    EqOn u (KWHmu396.Tq 0 0 q) (KWMW268.Q0box 0) ∧
    (∃ C : Real, 0 ≤ C ∧ KWFprime255.RhoBound C u ∧
      ∀ i : Fin 4, KWFprime255.RhoBound C (RhoD u i)) ∧ TraceBC u

theorem atHeight_y (x : Fin 3 → Real) (y : Real) : atHeight x y 3 = y := rfl
theorem atHeight_tangential (x : Fin 3 → Real) (y : Real) (i : Fin 3) :
    atHeight x y i.castSucc = x i := by simp [atHeight, i.isLt]
theorem atHeight_slab (x : Fin 3 → Real) {y : Real} (hy : y ∈ Ioo 0 4) :
    atHeight x y ∈ KWMW272.Slab := hy
theorem Q_sub_slab : KWMW268.Q0box 0 ⊆ KWMW272.Slab := fun _ h => h.2

theorem RhoD_zero (i : Fin 4) : RhoD 0 i = 0 := by
  funext p; simp [RhoD]

/-- Only on the differentiability region: total fderiv is not asserted additive elsewhere. -/
theorem RhoD_add {u v : Point → KWFmu370.St}
    (hu : ContDiffOn Real 1 u KWMW272.Slab)
    (hv : ContDiffOn Real 1 v KWMW272.Slab) (i : Fin 4) :
    EqOn (RhoD (u + v) i) (RhoD u i + RhoD v i) KWMW272.Slab := by
  intro p hp
  have du := ((hu.differentiableOn (by norm_num)) p hp).differentiableAt
    (KWMW272.Slab_open.mem_nhds hp)
  have dv := ((hv.differentiableOn (by norm_num)) p hp).differentiableAt
    (KWMW272.Slab_open.mem_nhds hp)
  have he := (du.hasFDerivAt.add dv.hasFDerivAt).fderiv
  change p 3 • fderiv Real (fun x => u x + v x) p _ = _
  rw [he]
  simp only [ContinuousLinearMap.add_apply, Pi.add_apply, RhoD, smul_add]

theorem RhoD_smul (c : Real) {u : Point → KWFmu370.St}
    (hu : ContDiffOn Real 1 u KWMW272.Slab) (i : Fin 4) :
    EqOn (RhoD (c • u) i) (c • RhoD u i) KWMW272.Slab := by
  intro p hp
  have du := ((hu.differentiableOn (by norm_num)) p hp).differentiableAt
    (KWMW272.Slab_open.mem_nhds hp)
  have he := (du.hasFDerivAt.const_smul c).fderiv
  change p 3 • fderiv Real (fun x => c • u x) p _ = _
  rw [he]
  simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, RhoD]
  exact smul_comm _ _ _

theorem RhoBound_congr {C : Real} {u v : Point → KWFmu370.St}
    (he : EqOn u v (KWMW268.Q0box 0)) (hu : KWFprime255.RhoBound C u) :
    KWFprime255.RhoBound C v := by
  constructor
  · intro p hp; rw [← he hp]; exact hu.1 p hp
  · intro p hp q hq hd; rw [← he hp, ← he hq]; exact hu.2 p hp q hq hd

theorem RhoBound_zero : KWFprime255.RhoBound 0 (0 : Point → KWFmu370.St) := by
  constructor
  · intro p hp; simp
  · intro p hp q hq hd; simp

theorem RhoBound_add {C D : Real} {u v : Point → KWFmu370.St}
    (hu : KWFprime255.RhoBound C u) (hv : KWFprime255.RhoBound D v) :
    KWFprime255.RhoBound (C + D) (u + v) := by
  constructor
  · intro p hp; exact (norm_add_le _ _).trans (add_le_add (hu.1 p hp) (hv.1 p hp))
  · intro p hp q hq hd
    calc ‖(u + v) p - (u + v) q‖ = ‖(u p - u q) + (v p - v q)‖ := by
          congr 1; change u p + v p - (u q + v q) = _; abel
      _ ≤ ‖u p - u q‖ + ‖v p - v q‖ := norm_add_le _ _
      _ ≤ C * (dist p q / p 3) ^ (1/3 : Real) + D * (dist p q / p 3) ^ (1/3 : Real) :=
          add_le_add (hu.2 p hp q hq hd) (hv.2 p hp q hq hd)
      _ = (C + D) * (dist p q / p 3) ^ (1/3 : Real) := by ring

theorem RhoBound_smul (c : Real) {C : Real} {u : Point → KWFmu370.St}
    (hu : KWFprime255.RhoBound C u) : KWFprime255.RhoBound (|c| * C) (c • u) := by
  constructor
  · intro p hp; change ‖c • u p‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu.1 p hp) (abs_nonneg c)
  · intro p hp q hq hd; change ‖c • u p - c • u q‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.2 p hp q hq hd) (abs_nonneg c)

theorem TraceBC_zero : TraceBC 0 := by
  intro x; simpa only [Pi.zero_apply, map_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : Real => (0 : KWFmu370.St)) _ _)

theorem TraceBC_add {u v : Point → KWFmu370.St} (hu : TraceBC u) (hv : TraceBC v) :
    TraceBC (u + v) := by
  intro x
  simpa only [Pi.add_apply, map_add, add_zero] using (hu x).add (hv x)

theorem TraceBC_smul (c : Real) {u : Point → KWFmu370.St} (hu : TraceBC u) :
    TraceBC (c • u) := by
  intro x
  simpa only [Pi.smul_apply, map_smul, smul_zero] using (hu x).const_smul c

theorem XPred_zero : XPred 0 := by
  refine ⟨0, contDiffOn_const, fun _ _ _ => rfl, ?_, ⟨0, le_rfl, RhoBound_zero, ?_⟩,
    TraceBC_zero⟩
  · intro p hp; simp
  · intro i; rw [RhoD_zero]; exact RhoBound_zero

theorem XPred_add {q r : KWHmu396.HmuQ 0 0} (hq : XPred q) (hr : XPred r) :
    XPred (q + r) := by
  obtain ⟨u, hu, hup, huq, ⟨C, hC, hCu, hCi⟩, htu⟩ := hq
  obtain ⟨v, hv, hvp, hvr, ⟨D, hD, hDv, hDi⟩, htv⟩ := hr
  refine ⟨u + v, hu.add hv, ?_, ?_,
    ⟨C + D, add_nonneg hC hD, RhoBound_add hCu hDv, ?_⟩, TraceBC_add htu htv⟩
  · intro p hp i; change u _ + v _ = u p + v p; rw [hup p hp i, hvp p hp i]
  · intro p hp; simp only [map_add, Pi.add_apply, huq hp, hvr hp]
  · intro i
    exact RhoBound_congr (fun p hp => (RhoD_add hu hv i (Q_sub_slab hp)).symm)
      (RhoBound_add (hCi i) (hDi i))

theorem XPred_smul (c : Real) {q : KWHmu396.HmuQ 0 0} (hq : XPred q) :
    XPred (c • q) := by
  obtain ⟨u, hu, hup, huq, ⟨C, hC, hCu, hCi⟩, htu⟩ := hq
  refine ⟨c • u, hu.const_smul c, ?_, ?_,
    ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, RhoBound_smul c hCu, ?_⟩, TraceBC_smul c htu⟩
  · intro p hp i; change c • u _ = c • u p; rw [hup p hp i]
  · intro p hp; simp only [map_smul, Pi.smul_apply, huq hp]
  · intro i
    exact RhoBound_congr (fun p hp => (RhoD_smul c hu i (Q_sub_slab hp)).symm)
      (RhoBound_smul c (hCi i))

noncomputable def XPredSub : Submodule Real (KWHmu396.HmuQ 0 0) where
  carrier := {q | XPred q}
  zero_mem' := XPred_zero
  add_mem' := XPred_add
  smul_mem' := XPred_smul

noncomputable def Xprime : Type := {q : KWHmu396.HmuQ 0 0 // XPred q}
noncomputable instance : AddCommGroup Xprime := inferInstanceAs (AddCommGroup XPredSub)
noncomputable instance : Module Real Xprime := inferInstanceAs (Module Real XPredSub)
theorem Xprime_zero_val : (0 : Xprime).val = 0 := rfl
theorem Xprime_add_val (q r : Xprime) : (q + r).val = q.val + r.val := rfl
theorem Xprime_smul_val (c : Real) (q : Xprime) : (c • q).val = c • q.val := rfl

theorem TraceBC_const_iff (v : KWFmu370.St) :
    TraceBC (fun _ : Point => v) ↔ KWXprimeU0.PiPlus v = 0 := by
  haveI : NeBot (nhdsWithin (4 : Real) (Ioo 0 4)) :=
    right_nhdsWithin_Ioo_neBot (by norm_num)
  constructor
  · intro h
    exact tendsto_nhds_unique tendsto_const_nhds (h (fun _ => 0))
  · intro h x
    simp only [h]
    exact tendsto_const_nhds

theorem TraceBC_vminus : TraceBC (fun _ : Point => KWXprimeU0.vminusSt) :=
  (TraceBC_const_iff _).2 KWXprimeU0.PiPlus_vminus

theorem vplus_ne_zero : KWXprimeU0.vplusSt ≠ 0 := by
  intro h
  have he := congrArg (fun v : KWFmu370.St => v.1 0 0) h
  norm_num [KWXprimeU0.vplusSt] at he

theorem not_TraceBC_vplus : ¬ TraceBC (fun _ : Point => KWXprimeU0.vplusSt) := by
  intro h
  exact vplus_ne_zero (KWXprimeU0.PiPlus_vplus.symm.trans ((TraceBC_const_iff _).1 h))

/-- Interior agreement suffices even at tangential seam coordinates. -/
theorem TraceBC_congr_slab {u v : Point → KWFmu370.St}
    (he : EqOn u v KWMW272.Slab) : TraceBC u ↔ TraceBC v := by
  have hev (x : Fin 3 → Real) :
      (fun y : Real => KWXprimeU0.PiPlus (u (atHeight x y))) =ᶠ[nhdsWithin 4 (Ioo 0 4)]
      (fun y : Real => KWXprimeU0.PiPlus (v (atHeight x y))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [he (atHeight_slab x hy)]
  constructor
  · intro h x; exact (h x).congr' (hev x)
  · intro h x; exact (h x).congr' (hev x).symm

theorem lower_face_excluded (x : Fin 3 → Real) : atHeight x 0 ∉ KWMW272.Slab := by
  simp [KWMW272.Slab, atHeight_y]
theorem upper_face_excluded (x : Fin 3 → Real) : atHeight x 4 ∉ KWMW272.Slab := by
  simp [KWMW272.Slab, atHeight_y]

end KWXprimeU1
