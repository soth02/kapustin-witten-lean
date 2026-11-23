import A3OrdinaryTraceRate

noncomputable section
namespace KWA3GrowthCalculus
open KWTargetPerturbation KWTargetApproximation Set
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Concrete pointwise growth on an ordinary coordinate collar. All constants
and one common positive height precede the points and heights. This definition
contains no PDE, derivative, parametrix or abstract membership assertion. -/
def HasCollarGrowth (K : Set BoundaryPoint) (a : ℝ) (f : Point → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
    ∀ q ∈ K, ∀ y : ℝ, 0 < y → y < eta → ‖f (extendPoint q y)‖ ≤ C*y^a

theorem growth_zero (K : Set BoundaryPoint) (a : ℝ) :
    HasCollarGrowth K a (fun _ : Point => (0 : E)) := by
  refine ⟨0,le_rfl,1,by norm_num,le_rfl,?_⟩
  intros
  simp

theorem growth_weaken {K : Set BoundaryPoint} {a b : ℝ} {f : Point → E}
    (hf : HasCollarGrowth K a f) (hba : b ≤ a) : HasCollarGrowth K b f := by
  obtain ⟨C,hC,eta,heta,he1,hf⟩ := hf
  refine ⟨C,hC,eta,heta,he1,?_⟩
  intro q hq y hy hye
  exact (hf q hq y hy hye).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy (hye.le.trans he1) hba) hC)

theorem growth_add {K : Set BoundaryPoint} {a : ℝ} {f g : Point → E}
    (hf : HasCollarGrowth K a f) (hg : HasCollarGrowth K a g) :
    HasCollarGrowth K a (fun p => f p+g p) := by
  obtain ⟨C,hC,eta,heta,he1,hf⟩ := hf
  obtain ⟨D,hD,zeta,hzeta,hz1,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,min eta zeta,lt_min heta hzeta,
    (min_le_left _ _).trans he1,?_⟩
  intro q hq y hy hye
  calc
    ‖f (extendPoint q y)+g (extendPoint q y)‖ ≤
        ‖f (extendPoint q y)‖+‖g (extendPoint q y)‖ := norm_add_le _ _
    _ ≤ C*y^a+D*y^a := add_le_add
      (hf q hq y hy (hye.trans_le (min_le_left _ _)))
      (hg q hq y hy (hye.trans_le (min_le_right _ _)))
    _ = _ := by ring

theorem growth_sum {ι : Type*} (s : Finset ι) {K : Set BoundaryPoint} {a : ℝ}
    (f : ι → Point → E) (hf : ∀ i ∈ s, HasCollarGrowth K a (f i)) :
    HasCollarGrowth K a (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using growth_zero (E := E) K a
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using growth_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A genuinely bounded pointwise linear action preserves the growth order.
Linearity itself is unnecessary for this norm consequence. -/
theorem growth_bounded_action {K : Set BoundaryPoint} {a : ℝ} {f : Point → E}
    (B : Point → E → F) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ q ∈ K, ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ u : E,
      ‖B (extendPoint q y) u‖ ≤ M*‖u‖)
    (hf : HasCollarGrowth K a f) : HasCollarGrowth K a (fun p => B p (f p)) := by
  obtain ⟨C,hC,eta,heta,he1,hf⟩ := hf
  refine ⟨M*C,mul_nonneg hM hC,eta,heta,he1,?_⟩
  intro q hq y hy hye
  exact (hB q hq y hy (hye.le.trans he1) _).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf q hq y hy hye) hM)

/-- Multiplication adds the actual height exponents. The explicit norm bound
may later be instantiated with the finite KW quadratic rows. -/
theorem growth_bilinear {K : Set BoundaryPoint} {a b : ℝ} {f : Point → E} {g : Point → F}
    (B : Point → E → F → G) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ q ∈ K, ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ u : E, ∀ v : F,
      ‖B (extendPoint q y) u v‖ ≤ M*‖u‖*‖v‖)
    (hf : HasCollarGrowth K a f) (hg : HasCollarGrowth K b g) :
    HasCollarGrowth K (a+b) (fun p => B p (f p) (g p)) := by
  obtain ⟨C,hC,eta,heta,he1,hf⟩ := hf
  obtain ⟨D,hD,zeta,hzeta,hz1,hg⟩ := hg
  refine ⟨M*C*D,mul_nonneg (mul_nonneg hM hC) hD,min eta zeta,lt_min heta hzeta,
    (min_le_left _ _).trans he1,?_⟩
  intro q hq y hy hye
  have hfy := hf q hq y hy (hye.trans_le (min_le_left _ _))
  have hgy := hg q hq y hy (hye.trans_le (min_le_right _ _))
  calc
    _ ≤ M*‖f (extendPoint q y)‖*‖g (extendPoint q y)‖ :=
      hB q hq y hy ((hye.le.trans (min_le_left _ _)).trans he1) _ _
    _ ≤ (M*(C*y^a))*(D*y^b) := mul_le_mul
      (mul_le_mul_of_nonneg_left hfy hM) hgy (norm_nonneg _) (by positivity)
    _ = (M*C*D)*y^(a+b) := by rw [Real.rpow_add hy]; ring

end KWA3GrowthCalculus
