import CJointAdmission

/-! # Packet 013 frozen interface: the charge-one angular operator data on the fiber

Literal finite data of the normalized static charge-one operator `H = p₀ᵀ L` of
`outputs/full-kw-project/scripts/verify_linear_energy.py` (`symbols`, `mass`, `background`,
`normalized_clifford`), in the frozen input order `a0 a1 a2 a3 b0 b1 b2 b3` (form slot
`f = component + 4·field`) tensored with the Lie index `(T,X,Y)`; see `../MODEL-MATCH.md`.

* `K j` (`j = 1,2,3` ↔ `Fin 3` index `0,1,2`) and `N i` are the seven integer `8×8` normalized Clifford
  matrices, copied entry by entry from `build/model-match-matrices.json` (pure-Python rederivation of the
  script's `normalized_clifford`; convention evidence, not a Lean proof of any Clifford relation).
* `formAct M` acts by `M` on the form slot and by the identity on the Lie index; `lieAct φ` acts by
  `ad(φ) = φ ×` (the accepted `KWStaticKWAlgebra.bracket`) on the Lie index and by the identity on the form slot.
* `physOperator v z` is the actual static operator `Σ_j K_j ∂_j + Σ_j K_j ad(A_j(z)) + Σ_i N_i ad(Φ_i(z))`
  applied to the 24 slice coefficients at the spatial point `z`, with the charge-one seed `spatialA/spatialPhi`
  (`background()` of the script with `(x,w,y,R) = (z 0, z 1, z 2, |z|)`).
* `gammaFiber n = Σ_j n_j K_j`, `tangentialTerm` (the `T` term from the accepted derivative slots),
  `potentialTerm` (the `V` term, every `1/n₃` routed through the accepted Hardy slots) and the frozen
  `bFiber n x y = -Γ(n)(T y + V(n)(x,y)) - x`, i.e. `B₁ = -Γ(T+V) - I` of `ANGULAR_STRUCTURE_020.md` §1.

Nothing here proves a Clifford relation, an isometry, a bound, measurability, an `L²` realization or an
operator identity; those are the packet's later modules. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports

/-! ## 1. Slot bookkeeping -/

/-- Form slot `(field, component)`: field `0` = connection perturbation `a` (`v.1`), `1` = Higgs perturbation
`b` (`v.2`); component `0..3` = `(t,x,w,y)`.  With the Lie index `Fin 3` this is the accepted
`Slot = Fin 2 × Fin 4 × Fin 3` (`sliceCoefficient v z (f, c, k) = (if f = 0 then v.1 else v.2) z c k`). -/
abbrev FormSlot := Fin 2 × Fin 4

/-- Spatial coordinate 0,1,2 corresponds to form component 1,2,3, skipping time. -/
noncomputable def spatialConnectionIndex (j : Fin 3) : Fin 4 := j.succ
@[simp] theorem spatialConnectionIndex_val (j : Fin 3) :
    (spatialConnectionIndex j).val = j.val + 1 := rfl

/-- The frozen eight-slot order `a0 a1 a2 a3 b0 b1 b2 b3`. -/
noncomputable def formIdx (f : FormSlot) : Fin 8 := ⟨f.2.val + 4 * f.1.val, by omega⟩

theorem slot_eq (s : Slot) : s = (s.1, s.2.1, s.2.2) := rfl

/-! ## 2. The seven normalized Clifford matrices (literal integer tables) -/

noncomputable def K1 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]]
noncomputable def K2 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]]
noncomputable def K3 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]]
noncomputable def N0 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1],
    ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]
noncomputable def N1 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0]]
noncomputable def N2 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]]
noncomputable def N3 : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0]]

/-- `K 0, K 1, K 2` are `K₁, K₂, K₃` (the `x, w, y` directions). -/
noncomputable def K : Fin 3 → Fin 8 → Fin 8 → ℝ := ![K1, K2, K3]
/-- `N 0 … N 3` are `N₀ … N₃` (the `t, x, w, y` Higgs components). -/
noncomputable def N : Fin 4 → Fin 8 → Fin 8 → ℝ := ![N0, N1, N2, N3]

/-! ## 3. Fiber actions -/

/-- Action of an `8×8` matrix on the form slot, identity on the Lie index. -/
noncomputable def formAct (M : Fin 8 → Fin 8 → ℝ) (x : ValueVec) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot =>
    ∑ f : FormSlot, M (formIdx (s.1, s.2.1)) (formIdx f) * x (f.1, f.2, s.2.2))

@[simp] theorem formAct_apply (M : Fin 8 → Fin 8 → ℝ) (x : ValueVec) (s : Slot) :
    formAct M x s = ∑ f : FormSlot, M (formIdx (s.1, s.2.1)) (formIdx f) * x (f.1, f.2, s.2.2) := rfl

/-- Action of `ad(φ) = φ ×` (accepted `bracket`) on the Lie index, identity on the form slot. -/
noncomputable def lieAct (φ : Fin 3 → ℝ) (x : ValueVec) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => bracket φ (fun k => x (s.1, s.2.1, k)) s.2.2)

@[simp] theorem lieAct_apply (φ : Fin 3 → ℝ) (x : ValueVec) (s : Slot) :
    lieAct φ x s = bracket φ (fun k => x (s.1, s.2.1, k)) s.2.2 := rfl

/-! ## 4. The charge-one seed: spatial form and angular (radius-one) form -/

/-- `R = |z|` with `z = (x, w, y)`. -/
noncomputable def spatialR (z : SpatialPoint) : ℝ := Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)

/-- `A₁ = (w/R², 0, 0)`, `A₂ = (-x/R², 0, 0)`, `A₀ = A₃ = 0` (script `background()`). -/
noncomputable def spatialA (z : SpatialPoint) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![z 1 / spatialR z ^ 2, 0, 0], ![-(z 0) / spatialR z ^ 2, 0, 0], ![0, 0, 0]]

/-- `Φ₀ = (1/y + y/R², 0, 0)`, `Φ₁ = (0, x/(Ry), w/(Ry))`, `Φ₂ = (0, -w/(Ry), x/(Ry))`, `Φ₃ = 0`. -/
noncomputable def spatialPhi (z : SpatialPoint) : Fin 4 → Fin 3 → ℝ :=
  ![![1 / z 2 + z 2 / spatialR z ^ 2, 0, 0],
    ![0, z 0 / (spatialR z * z 2), z 1 / (spatialR z * z 2)],
    ![0, -(z 1) / (spatialR z * z 2), z 0 / (spatialR z * z 2)],
    ![0, 0, 0]]

/-- Radius-one connection coefficients `(n₂,0,0), (-n₁,0,0)`. -/
noncomputable def seedA (n : E3) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![n 1, 0, 0], ![-(n 0), 0, 0], ![0, 0, 0]]

/-- Bounded part of the radius-one Higgs coefficients: `Φ₀ ∋ (n₃,0,0)`. -/
noncomputable def seedPhiReg (n : E3) : Fin 4 → Fin 3 → ℝ :=
  ![![n 2, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Coefficient of `1/n₃` in the radius-one Higgs coefficients: `(1,0,0), (0,n₁,n₂), (0,-n₂,n₁), 0`.
`Φ_i(n) = seedPhiReg n i + n₃⁻¹ • seedPhiSing n i`. -/
noncomputable def seedPhiSing (n : E3) : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, n 0, n 1], ![0, -(n 1), n 0], ![0, 0, 0]]

/-! ## 5. The actual physical operator at a spatial point -/

/-- The 24 slice coefficients at `z` as a fiber vector. -/
noncomputable def valueAt (v : SliceCorrection) (z : SpatialPoint) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => sliceCoefficient v z s)

/-- The 24 actual `j`-th spatial coordinate derivatives at `z`. -/
noncomputable def derivAt (v : SliceCorrection) (z : SpatialPoint) (j : Fin 3) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => spatialCoordDeriv (fun q => sliceCoefficient v q s) z j)

@[simp] theorem valueAt_apply (v : SliceCorrection) (z : SpatialPoint) (s : Slot) :
    valueAt v z s = sliceCoefficient v z s := rfl
@[simp] theorem derivAt_apply (v : SliceCorrection) (z : SpatialPoint) (j : Fin 3) (s : Slot) :
    derivAt v z j s = spatialCoordDeriv (fun q => sliceCoefficient v q s) z j := rfl

/-- **The actual normalized static charge-one operator** `p₀ᵀ L` (t-derivative and `A_t` absent), pointwise. -/
noncomputable def physOperator (v : SliceCorrection) (z : SpatialPoint) : ValueVec :=
  (∑ j : Fin 3, formAct (K j) (derivAt v z j))
    + (∑ j : Fin 3, formAct (K j) (lieAct (spatialA z (spatialConnectionIndex j)) (valueAt v z)))
    + ∑ i : Fin 4, formAct (N i) (lieAct (spatialPhi z i) (valueAt v z))

/-! ## 6. The angular fiber data -/

/-- `Γ(n) = Σ_j n_j K_j`. -/
noncomputable def gammaFiber (n : E3) (x : ValueVec) : ValueVec := ∑ j : Fin 3, n j • formAct (K j) x

/-- The derivative slots `y (Sum.inl (s, j))` of an angular value, as a fiber vector for fixed `j`. -/
noncomputable def derivPart (y : AngularValue) (j : Fin 3) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => y (Sum.inl (s, j)))

/-- The Hardy slots `y (Sum.inr s)` of an angular value. -/
noncomputable def hardyPart (y : AngularValue) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => y (Sum.inr s))

@[simp] theorem derivPart_apply (y : AngularValue) (j : Fin 3) (s : Slot) :
    derivPart y j s = y (Sum.inl (s, j)) := rfl
@[simp] theorem hardyPart_apply (y : AngularValue) (s : Slot) : hardyPart y s = y (Sum.inr s) := rfl

/-- `T y = Σ_j K_j (∂tan_j slots)`. -/
noncomputable def tangentialTerm (y : AngularValue) : ValueVec := ∑ j : Fin 3, formAct (K j) (derivPart y j)

/-- `V(n)(x,y) = Σ_j K_j ad(A_j(n)) x + Σ_i N_i ad(Φ_i^reg(n)) x + Σ_i N_i ad(Φ_i^sing(n)) (Hardy slots of y)`. -/
noncomputable def potentialTerm (n : E3) (x : ValueVec) (y : AngularValue) : ValueVec :=
  (∑ j : Fin 3, formAct (K j) (lieAct (seedA n (spatialConnectionIndex j)) x))
    + (∑ i : Fin 4, formAct (N i) (lieAct (seedPhiReg n i) x))
    + ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiSing n i) (hardyPart y))

/-- **The frozen `B₁` fiber map**: `B₁ = -Γ(n)(T + V(n)) - I`. -/
noncomputable def bFiber (n : E3) (x : ValueVec) (y : AngularValue) : ValueVec :=
  -(gammaFiber n (tangentialTerm y + potentialTerm n x y)) - x

/-! ## 7. Literal core identities of the slot bookkeeping (rfl) -/

theorem valueAt_polarR (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueAt v (polarR r u) = valueOutput v r u := rfl

theorem derivPart_angularOutput (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) (s : Slot) :
    derivPart (angularOutput v r u) j s = angularDeriv (fun q => sliceCoefficient v q s) u r j := rfl

theorem hardyPart_angularOutput (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    hardyPart (angularOutput v r u) s = sliceCoefficient v (polarR r u) s / (u : E3) 2 := rfl

end KWAngularOperator

#print axioms KWAngularOperator.physOperator
#print axioms KWAngularOperator.bFiber
#print axioms KWAngularOperator.gammaFiber
