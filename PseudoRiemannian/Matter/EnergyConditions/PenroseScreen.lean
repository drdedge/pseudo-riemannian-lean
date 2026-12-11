import PseudoRiemannian.Matter.EnergyConditions.ScreenExpansion

/-!
# Curvature of a null screen

The Jacobi equation uses the endomorphism E ↦ R(E,k)k. The two null
contributions to its ordinary trace vanish by the curvature symmetries.
Thus its trace on any orthonormal screen is precisely Ric(k,k).
-/

namespace PseudoRiemannian.MetricField

open scoped Matrix

variable {n : ℕ} (g : MetricField n) {x : Fin n → ℝ}

local notation "V" => (Fin n → ℝ)

/-- Application of the curvature tensor R(X,Y)Z. -/
noncomputable def curvatureOp (x X Y Z : V) (α : Fin n) : ℝ :=
  ∑ ν, ∑ ρ, ∑ σ, g.riemann α ν ρ σ x * Z ν * X ρ * Y σ

/-- Jacobi endomorphism in direction k. -/
noncomputable def jacobiVector (x k E : V) : V := g.curvatureOp x E k k

/-- The transverse tidal bilinear form. -/
noncomputable def screenTidal (x k E F : V) : ℝ := g.inner x (g.jacobiVector x k E) F

theorem curvatureOp_inner (hx : x ∈ g.domain) (X Y Z W : V) :
    g.inner x (g.curvatureOp x X Y Z) W =
      ∑ α, ∑ ν, ∑ ρ, ∑ σ, g.riemannLower α ν ρ σ x * W α * Z ν * X ρ * Y σ := by
  rw [g.inner_symm hx]
  unfold inner curvatureOp
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [riemannLower, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem curvatureOp_skew (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (X Y Z W : V) :
    g.inner x (g.curvatureOp x X Y Z) W = -g.inner x (g.curvatureOp x X Y W) Z := by
  rw [g.curvatureOp_inner hx, g.curvatureOp_inner hx, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [g.riemannLower_antisymm_first hx hg α ν ρ σ]
  ring

/-- Sign relating the second variation commutator to the tidal form. -/
theorem curvatureOp_self_tidal (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (k E : V) :
    g.inner x (g.curvatureOp x E k E) k = -g.screenTidal x k E E :=
  g.curvatureOp_skew hx hg E k E k

theorem jacobiVector_self (x k : V) : g.jacobiVector x k k = 0 := by
  ext α
  change (∑ ν, ∑ ρ, ∑ σ, g.riemann α ν ρ σ x * k ν * k ρ * k σ) = 0
  refine Finset.sum_eq_zero fun ν _ => ?_
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [g.riemann_antisymm_last α ν ρ σ x]
  ring

theorem screenTidal_symm (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (k E F : V) :
    g.screenTidal x k E F = g.screenTidal x k F E := by
  simp only [screenTidal, jacobiVector, g.curvatureOp_inner hx]
  conv_lhs =>
    enter [2, α]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  conv_lhs =>
    enter [2, α]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  rw [g.riemannLower_pair_symm hx hg α ν ρ σ]
  ring

theorem screenTidal_smul (x k E F : V) (a b : ℝ) :
    g.screenTidal x k (a • E) (b • F) = a * b * g.screenTidal x k E F := by
  have he : g.jacobiVector x k (a • E) = fun i => a * g.jacobiVector x k E i := by
    ext i
    simp only [jacobiVector, curvatureOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  unfold screenTidal
  rw [he, g.inner_smul_left]
  change a * g.inner x _ (fun i => b * F i) = _
  rw [g.inner_smul_right, mul_assoc]

private noncomputable def jacobiMatrix (x k : V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun ρ α => ∑ ν, ∑ σ, g.riemann α ν ρ σ x * k ν * k σ

private theorem jacobiMatrix_apply (x k E : V) :
    (fun α => ∑ ρ, E ρ * g.jacobiMatrix x k ρ α) = g.jacobiVector x k E := by
  ext α
  simp only [jacobiMatrix, Matrix.of_apply, jacobiVector, curvatureOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem jacobiMatrix_trace (x k : V) :
    (g.jacobiMatrix x k).trace = ∑ ν, ∑ σ, g.ricci ν σ x * k ν * k σ := by
  simp only [Matrix.trace, Matrix.diag_apply, jacobiMatrix, Matrix.of_apply, ricci, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The sum of the spacelike tidal curvatures is the Ricci contraction.
The second null normal need not be normalized to pair to −1 with k. -/
theorem ricci_eq_screenTidal (g : MetricField 4) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (k l : Fin 4 → ℝ) (E : Fin 2 → Fin 4 → ℝ)
    (hk : g.IsNull x k) (hl : g.IsNull x l) (hkl : g.inner x k l ≠ 0)
    (hkE : ∀ i, g.inner x k (E i) = 0) (hlE : ∀ i, g.inner x l (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) :
    (∑ ν, ∑ σ, g.ricci ν σ x * k ν * k σ) = ∑ i, g.screenTidal x k (E i) (E i) := by
  have hu : g.inner x (g.jacobiVector x k k) l = 0 := by
    simp [g.jacobiVector_self, inner]
  have hv : g.inner x (g.jacobiVector x k l) k = 0 := by
    exact eq_zero_of_neg_eq (g.curvatureOp_skew hx hg l k k k).symm
  rw [← g.jacobiMatrix_trace, g.trace_eq_null_screen hx k l E hk hl hkl hkE hlE hE]
  simp only [g.jacobiMatrix_apply, hu, hv, zero_div, zero_add, screenTidal]

end PseudoRiemannian.MetricField
