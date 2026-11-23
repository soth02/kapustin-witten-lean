import RowA0350
import RowA1350
import RowA2350
import RowA3350
import RowS0350
import RowS1350
import RowS2350
import RowS3350
import LinProof321
import Nonvac272
/-! Job 350: the concrete `L0` = D268 transport of the 149 model operator `P149` (physicalLinear at the
149 background `bg149`, Bg350.lean), built exactly as 321's `PhysLm` (Phys321.lean:45-86) with `Pstd`
replaced by `P149`; pointwise linearity PROVED from the eight row files Row{A,S}{0..3}350. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL0350
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321

/-- Pointwise additivity and homogeneity of the 149 operator at differentiable corrections (PROVED). -/
theorem p149Lin :
    (∀ (v w : Correction) (p : Point), DifferentiableAt ℝ v.1 p → DifferentiableAt ℝ v.2 p →
      DifferentiableAt ℝ w.1 p → DifferentiableAt ℝ w.2 p → P149 (v + w) p = P149 v p + P149 w p) ∧
    (∀ (c : ℝ) (v : Correction) (p : Point), DifferentiableAt ℝ v.1 p → DifferentiableAt ℝ v.2 p →
      P149 (c • v) p = c • P149 v p) := by
  refine ⟨fun v w p hv1 hv2 hw1 hw2 => ?_, fun c v p hv1 hv2 => ?_⟩
  · funext r
    fin_cases r
    · exact P149_add_row0 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row1 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row2 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row3 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row4 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row5 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row6 v w p hv1 hv2 hw1 hw2
    · exact P149_add_row7 v w p hv1 hv2 hw1 hw2
  · funext r
    fin_cases r
    · exact P149_smul_row0 c v p hv1 hv2
    · exact P149_smul_row1 c v p hv1 hv2
    · exact P149_smul_row2 c v p hv1 hv2
    · exact P149_smul_row3 c v p hv1 hv2
    · exact P149_smul_row4 c v p hv1 hv2
    · exact P149_smul_row5 c v p hv1 hv2
    · exact P149_smul_row6 c v p hv1 hv2
    · exact P149_smul_row7 c v p hv1 hv2

/-- Pointwise transported 149 formula (zero off the open chart cube). -/
def phys149 (k : ℕ) (f : StateField) (p : Point) : KWAlignedAugmentedSource.Value :=
  if p ∈ Q0box k then P149 (corrOf f) p else 0

theorem phys149_add (k : ℕ) {f g : StateField} (hf : DifferentiableOn ℝ f (Q0box k))
    (hg : DifferentiableOn ℝ g (Q0box k)) (p : Point) : phys149 k (f + g) p = phys149 k f p + phys149 k g p := by
  unfold phys149
  split_ifs with hp
  · have hn := (Q0box_open k).mem_nhds hp
    have df := (hf p hp).differentiableAt hn
    have dg := (hg p hp).differentiableAt hn
    exact p149Lin.1 (corrOf f) (corrOf g) p df.fst df.snd dg.fst dg.snd
  · simp

theorem phys149_smul (k : ℕ) (c : ℝ) {f : StateField} (hf : DifferentiableOn ℝ f (Q0box k)) (p : Point) :
    phys149 k (c • f) p = c • phys149 k f p := by
  unfold phys149
  split_ifs with hp
  · have df := (hf p hp).differentiableAt ((Q0box_open k).mem_nhds hp)
    exact p149Lin.2 c (corrOf f) p df.fst df.snd
  · simp

/-- The transported 149 formula as a linear map on `DomT k`, output read at `chart k m`. -/
def W149 (k : ℕ) : DomT k →ₗ[ℝ] MSource k where
  toFun u m := phys149 k (T268 k (u : MState k)) (chart k m)
  map_add' u v := by
    funext m
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
    exact phys149_add k u.2 v.2 _
  map_smul' c u := by
    funext m
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]
    exact phys149_smul k c u.2 _

/-- **The concrete `L0`**: D268 transport of the 149 model operator, a value of the `Lm` binder type. -/
def L0 (k : ℕ) : MState k →ₗ[ℝ] MSource k :=
  Classical.choose (LinearMap.exists_extend (W149 k))

theorem L0_eq (k : ℕ) {u : MState k} (hu : u ∈ DomT k) (m : MPt k) :
    L0 k u m = phys149 k (T268 k u) (chart k m) := by
  have := Classical.choose_spec (LinearMap.exists_extend (W149 k))
  exact congrFun (congrArg (fun F => F ⟨u, hu⟩) this) m

/-- First test object: `L0 k` fills the `Lm` binder of `D268`. -/
def D268L0 (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) : KWMW248.ModelMaps (MState k) (MSource k) :=
  D268 k (L0 k) Gm

/-- **[H-L0] row** (330 STATEMENT.md:13): on every `u ∈ XlamS k lam`, at every point of `Q0box k`,
`L0 u` is the classical 149 operator `physicalLinear bg149` of the realized field. -/
theorem hL0_row (k : ℕ) (lam : ℝ) {u : MState k} (hu : u ∈ XlamS k lam) (m : MPt k)
    (hq : chart k m ∈ Q0box k) :
    L0 k u m = KWA1Operator.physicalLinear bg149 (corrOf (T268 k u)) (chart k m) := by
  rw [L0_eq k hu.2.1 m]
  simp only [phys149, if_pos hq]

/-- `f = r'/r = 1/y` below height 2 (where `rS = y`). -/
theorem f149_lo {y : ℝ} (hy : y < 2) : f149 y = y⁻¹ := by
  have hev : rS =ᶠ[𝓝 y] (fun x => x) :=
    Filter.eventually_of_mem (Iio_mem_nhds hy) fun x hx => rS_lo (le_of_lt hx)
  unfold f149
  rw [hev.deriv_eq, deriv_id'', rS_lo hy.le, one_div]

theorem bg149_lo (p : Point) (hp : p 3 < 2) :
    bg149.1 p = KWA4NahmPhysicalConnection.standardReference.1 p ∧
      bg149.2 p = KWA4NahmPhysicalConnection.standardReference.2 p := by
  refine ⟨rfl, ?_⟩
  funext i
  show f149 (p 3) • KWA4NahmTau.standardTriad i = (p 3)⁻¹ • KWA4NahmTau.standardTriad i
  rw [f149_lo hp]

/-- Below height 2 the 149 operator is the standard-reference operator `Pstd` (149 (a), now compiled). -/
theorem P149_eq_Pstd (v : Correction) (p : Point) (hp : p 3 < 2) : P149 v p = Pstd v p := by
  obtain ⟨h1, h2⟩ := bg149_lo p hp
  simp only [P149, Pstd, KWA1Operator.physicalLinear, h1, h2]

/-- Bridge to the accepted 321 seam binding: `L0` agrees with `PhysLm0` on `DomT` below height 2. -/
theorem L0_eq_PhysLm0_lo (k : ℕ) {u : MState k} (hu : u ∈ DomT k) (m : MPt k) (hm : chart k m 3 < 2) :
    L0 k u m = PhysLm0 k u m := by
  rw [L0_eq k hu, show PhysLm0 k = PhysLm pstdLin k from rfl, PhysLm_eq pstdLin k hu]
  unfold phys149 physT
  split_ifs
  · exact P149_eq_Pstd _ _ hm
  · rfl

end KWL0350
