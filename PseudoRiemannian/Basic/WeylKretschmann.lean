import PseudoRiemannian.Basic.CurvatureDefs

/-!
# Algebraic symmetries of the Weyl tensor and Kretschmann scalar identities

This file proves the fundamental algebraic symmetries and trace-free property of the `(0, 4)`
Weyl conformal curvature tensor `MetricField.weyl`, along with convenient rewriting identities
for the Kretschmann scalar `MetricField.kretschmann`:

* Antisymmetry in the last two indices (`weyl_antisymm_last`): `C_{αβμν} = -C_{αβνμ}`.
* Antisymmetry in the first two indices (`weyl_antisymm_first`): `C_{αβμν} = -C_{βαμν}`.
* Pair symmetry (`weyl_pair_symm`): `C_{αβμν} = C_{μναβ}`.
* Complete trace-freeness (`weyl_trace_free`): for `3 ≤ n`, `∑ α μ, g^{αμ} C_{αβμν} = 0`.
* Kretschmann scalar expansions (`riemannUpper_eq_sum_riemann`, `kretschmann_eq_riemann_sum`,
  `kretschmann_eq_riemannLower_sum`).
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Private helper: symmetry of the Ricci tensor `R_{σν} = R_{νσ}` from pair symmetry of the
lowered Riemann tensor, avoiding any dependency on `RicciEinstein.lean`. -/
private theorem ricci_symm_aux {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (σ ν : Fin n) :
    g.ricci σ ν x = g.ricci ν σ x := by
  unfold ricci
  have h : ∀ a b : Fin n, ∑ ρ : Fin n, g.riemann ρ a ρ b x =
      ∑ ρ : Fin n, ∑ α : Fin n, g.inv x ρ α * g.riemannLower α a ρ b x := by
    intro a b
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← g.sum_inv_mul_riemannLower hx ρ a ρ b]
  rw [h σ ν, h ν σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [g.inv_symm_apply hx ρ α, g.riemannLower_pair_symm hx hg α σ ρ ν]

/-- Antisymmetry of the Weyl tensor in the last two indices: `C_{αβμν} = -C_{αβνμ}`. -/
theorem weyl_antisymm_last (α β μ ν : Fin n) (x : Fin n → ℝ) :
    g.weyl α β μ ν x = -g.weyl α β ν μ x := by
  unfold weyl
  rw [g.riemannLower_antisymm_last α β μ ν x]
  ring

/-- Antisymmetry of the Weyl tensor in the first two indices (`C_{αβμν} = -C_{βαμν}`),
requiring a `C^2` metric on `g.domain`. -/
theorem weyl_antisymm_first {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (α β μ ν : Fin n) :
    g.weyl α β μ ν x = -g.weyl β α μ ν x := by
  unfold weyl
  rw [g.riemannLower_antisymm_first hx hg α β μ ν]
  ring

/-- Pair symmetry of the Weyl tensor (`C_{αβμν} = C_{μναβ}`), requiring a `C^2` metric
on `g.domain`. -/
theorem weyl_pair_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (α β μ ν : Fin n) :
    g.weyl α β μ ν x = g.weyl μ ν α β x := by
  unfold weyl
  rw [g.riemannLower_pair_symm hx hg α β μ ν,
      g.symm_apply hx α μ, g.symm_apply hx α ν, g.symm_apply hx β μ, g.symm_apply hx β ν,
      g.ricci_symm_aux hx hg β ν, g.ricci_symm_aux hx hg β μ,
      g.ricci_symm_aux hx hg α ν, g.ricci_symm_aux hx hg α μ]
  ring

/-- The Weyl tensor is trace-free on the first and third indices for `3 ≤ n`:
`∑ α μ, g^{αμ} C_{αβμν} = 0` for any `C^2` metric at `x ∈ g.domain`. -/
theorem weyl_trace_free {x : Fin n → ℝ} (hx : x ∈ g.domain) (_hg : g.IsSmooth 2)
    (hn : 3 ≤ n) (β ν : Fin n) :
    ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.weyl α β μ ν x = 0 := by
  have h1 : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.riemannLower α β μ ν x = g.ricci β ν x := by
    rw [Finset.sum_comm]
    unfold ricci
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← g.sum_inv_mul_riemannLower hx μ β μ ν]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [g.inv_symm_apply hx α μ]
  have htrace_g : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.val x α μ = (n : ℝ) := by
    have hrow : ∀ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.val x α μ = 1 := by
      intro α
      have := g.sum_inv_mul hx α α
      simp only [↓reduceIte] at this
      rw [← this]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [g.symm_apply hx α μ]
    simp [hrow]
  have h2a : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x α μ * g.ricci β ν x) =
      (n : ℝ) * g.ricci β ν x := by
    calc
      ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x α μ * g.ricci β ν x)
        = (∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.val x α μ) * g.ricci β ν x := by
          simp_rw [Finset.sum_mul, mul_assoc]
      _ = (n : ℝ) * g.ricci β ν x := by rw [htrace_g]
  have h2b : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x α ν * g.ricci β μ x) =
      g.ricci β ν x := by
    rw [Finset.sum_comm]
    calc
      ∑ μ : Fin n, ∑ α : Fin n, g.inv x α μ * (g.val x α ν * g.ricci β μ x)
        = ∑ μ : Fin n, (∑ α : Fin n, g.inv x μ α * g.val x α ν) * g.ricci β μ x := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [g.inv_symm_apply hx α μ]
          ring
      _ = ∑ μ : Fin n, (if μ = ν then (1 : ℝ) else 0) * g.ricci β μ x := by
          refine Finset.sum_congr rfl fun μ _ => by rw [g.sum_inv_mul hx μ ν]
      _ = g.ricci β ν x := by simp
  have h2c : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x β μ * g.ricci α ν x) =
      g.ricci β ν x := by
    calc
      ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x β μ * g.ricci α ν x)
        = ∑ α : Fin n, (∑ μ : Fin n, g.inv x α μ * g.val x μ β) * g.ricci α ν x := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [g.symm_apply hx β μ]
          ring
      _ = ∑ α : Fin n, (if α = β then (1 : ℝ) else 0) * g.ricci α ν x := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx α β]
      _ = g.ricci β ν x := by simp
  have h2d : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x β ν * g.ricci α μ x) =
      g.val x β ν * g.scalarCurvature x := by
    unfold scalarCurvature
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => by ring
  have h3a : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x α μ * g.val x β ν) =
      (n : ℝ) * g.val x β ν := by
    calc
      ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x α μ * g.val x β ν)
        = (∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.val x α μ) * g.val x β ν := by
          simp_rw [Finset.sum_mul, mul_assoc]
      _ = (n : ℝ) * g.val x β ν := by rw [htrace_g]
  have h3b : ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * (g.val x α ν * g.val x β μ) =
      g.val x β ν := by
    rw [Finset.sum_comm]
    calc
      ∑ μ : Fin n, ∑ α : Fin n, g.inv x α μ * (g.val x α ν * g.val x β μ)
        = ∑ μ : Fin n, (∑ α : Fin n, g.inv x μ α * g.val x α ν) * g.val x β μ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [g.inv_symm_apply hx α μ]
          ring
      _ = ∑ μ : Fin n, (if μ = ν then (1 : ℝ) else 0) * g.val x β μ := by
          refine Finset.sum_congr rfl fun μ _ => by rw [g.sum_inv_mul hx μ ν]
      _ = g.val x β ν := by simp
  have hexpand :
      ∑ α : Fin n, ∑ μ : Fin n, g.inv x α μ * g.weyl α β μ ν x =
        g.ricci β ν x -
          (1 / ((n : ℝ) - 2)) *
            ((n : ℝ) * g.ricci β ν x - g.ricci β ν x - g.ricci β ν x +
              g.val x β ν * g.scalarCurvature x) +
          (g.scalarCurvature x / (((n : ℝ) - 1) * ((n : ℝ) - 2))) *
            ((n : ℝ) * g.val x β ν - g.val x β ν) := by
    set c1 : ℝ := 1 / ((n : ℝ) - 2)
    set c2 : ℝ := g.scalarCurvature x / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    have hpt : ∀ α μ : Fin n,
        g.inv x α μ * g.weyl α β μ ν x =
          g.inv x α μ * g.riemannLower α β μ ν x -
          c1 * (g.inv x α μ * (g.val x α μ * g.ricci β ν x)) +
          c1 * (g.inv x α μ * (g.val x α ν * g.ricci β μ x)) +
          c1 * (g.inv x α μ * (g.val x β μ * g.ricci α ν x)) -
          c1 * (g.inv x α μ * (g.val x β ν * g.ricci α μ x)) +
          c2 * (g.inv x α μ * (g.val x α μ * g.val x β ν)) -
          c2 * (g.inv x α μ * (g.val x α ν * g.val x β μ)) := by
      intro α μ
      unfold weyl
      ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2a, h2b, h2c, h2d, h3a, h3b]
    ring
  rw [hexpand]
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- The fully raised Riemann tensor `R^{αβμν}` expressed via the `(1, 3)` Riemann tensor
`R^α_{bcd}` with three inverse metric contractions. -/
theorem riemannUpper_eq_sum_riemann {x : Fin n → ℝ} (hx : x ∈ g.domain) (α β μ ν : Fin n) :
    g.riemannUpper α β μ ν x =
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g.inv x β b * g.inv x μ c * g.inv x ν d * g.riemann α b c d x := by
  unfold riemannUpper
  calc
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g.inv x α a * g.inv x β b * g.inv x μ c * g.inv x ν d * g.riemannLower a b c d x
      = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x β b * g.inv x μ c * g.inv x ν d *
            (∑ a : Fin n, g.inv x α a * g.riemannLower a b c d x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x β b * g.inv x μ c * g.inv x ν d * g.riemann α b c d x := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun d _ => ?_
        rw [g.sum_inv_mul_riemannLower hx α b c d]

/-- The Kretschmann scalar expressed directly in terms of the `(1, 3)` Riemann tensor `R^α_{bcd}`
and the `(0, 4)` Riemann tensor `R_{αβμν}`:
`K = ∑ α β μ ν b c d, g^{βb} g^{μc} g^{νd} R^α_{bcd} R_{αβμν}`. -/
theorem kretschmann_eq_riemann_sum {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    g.kretschmann x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x β b * g.inv x μ c * g.inv x ν d *
            g.riemann α b c d x * g.riemannLower α β μ ν x := by
  unfold kretschmann
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [g.riemannUpper_eq_sum_riemann hx α β μ ν]
  simp_rw [Finset.sum_mul]

/-- The Kretschmann scalar expanded fully in terms of the `(0, 4)` Riemann tensor `R_{abcd}`
and four inverse metric factors. -/
theorem kretschmann_eq_riemannLower_sum (x : Fin n → ℝ) :
    g.kretschmann x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x α a * g.inv x β b * g.inv x μ c * g.inv x ν d *
            g.riemannLower a b c d x * g.riemannLower α β μ ν x := by
  unfold kretschmann riemannUpper
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp_rw [Finset.sum_mul]

end MetricField

end PseudoRiemannian
