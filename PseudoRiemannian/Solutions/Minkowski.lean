import PseudoRiemannian.Diagonal.Curvature

/-!
# Minkowski spacetime

This file defines `(n + 1)`-dimensional Minkowski spacetime `minkowski n : MetricField (n + 1)`
with mostly-plus signature `(-, +, …, +)` on `Set.univ`, and proves that it is smooth of every
order and identically flat: all Christoffel symbols, the Riemann tensor, the Ricci tensor, the
scalar curvature, the Einstein tensor, and the Kretschmann scalar vanish everywhere.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-- The `(n + 1)`-dimensional Minkowski metric `η = diag(-1, 1, …, 1)` on `Set.univ`,
packaged as a `DiagonalMetric (n + 1)`. -/
def minkowskiDiag (n : ℕ) : DiagonalMetric (n + 1) where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  diag := fun i _ => Fin.cases (-1 : ℝ) (fun _ => (1 : ℝ)) i
  diag_ne_zero _ _ i := by
    refine Fin.cases ?_ ?_ i <;> norm_num

/-- The `(n + 1)`-dimensional Minkowski spacetime metric `η = diag(-1, 1, …, 1)` as a
`MetricField (n + 1)`. -/
def minkowski (n : ℕ) : MetricField (n + 1) :=
  (minkowskiDiag n).toMetricField

/-- The time-time diagonal component of `minkowskiDiag n` is `-1`. -/
@[simp]
theorem minkowskiDiag_diag_zero (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (minkowskiDiag n).diag 0 x = -1 := rfl

/-- The spatial diagonal components of `minkowskiDiag n` are `1`. -/
@[simp]
theorem minkowskiDiag_diag_succ (n : ℕ) (i : Fin n) (x : Fin (n + 1) → ℝ) :
    (minkowskiDiag n).diag i.succ x = 1 := rfl

/-- Minkowski spacetime is `C^k` for every smoothness order `k : WithTop ℕ∞`. -/
theorem minkowski_isSmooth (n : ℕ) (k : WithTop ℕ∞) : (minkowski n).IsSmooth k := by
  rw [minkowski, DiagonalMetric.toMetricField_isSmooth]
  intro i
  exact contDiffOn_const

/-- All Christoffel symbols of Minkowski spacetime vanish everywhere. -/
theorem minkowski_christoffel_zero (n : ℕ) (i j k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    (minkowski n).christoffel i j k x = 0 := by
  rw [minkowski, DiagonalMetric.christoffel_diag_eq_inv_mul_lower _ (Set.mem_univ x)]
  have hlower : (minkowskiDiag n).toMetricField.christoffelLower i j k x = 0 := by
    unfold MetricField.christoffelLower
    have hconst : ∀ μ a b : Fin (n + 1),
        partialDeriv μ (fun y => (minkowskiDiag n).toMetricField.val y a b) x = 0 := by
      intro μ a b
      by_cases hab : a = b
      · subst hab
        rw [DiagonalMetric.partialDeriv_toMetricField_val_diag]
        exact partialDeriv_const μ _ x
      · exact DiagonalMetric.partialDeriv_toMetricField_val_offDiag _ μ hab x
    rw [hconst, hconst, hconst]
    ring
  rw [hlower, mul_zero]

/-- All components of the `(1, 3)` Riemann curvature tensor of Minkowski spacetime vanish. -/
theorem minkowski_riemann_zero (n : ℕ) (ρ σ μ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    (minkowski n).riemann ρ σ μ ν x = 0 := by
  unfold MetricField.riemann
  have hfun : ∀ a b c : Fin (n + 1), (minkowski n).christoffel a b c = fun _ => (0 : ℝ) := by
    intro a b c
    ext y
    exact minkowski_christoffel_zero n a b c y
  simp [hfun]

/-- All components of the Ricci tensor of Minkowski spacetime vanish. -/
theorem minkowski_ricci_zero (n : ℕ) (σ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    (minkowski n).ricci σ ν x = 0 := by
  unfold MetricField.ricci
  simp [minkowski_riemann_zero]

/-- The Ricci scalar curvature of Minkowski spacetime vanishes everywhere. -/
theorem minkowski_scalarCurvature_zero (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (minkowski n).scalarCurvature x = 0 := by
  rw [minkowski, DiagonalMetric.scalarCurvature_diag _ (Set.mem_univ x)]
  simp only [show (minkowskiDiag n).toMetricField = minkowski n from rfl, minkowski_ricci_zero,
    mul_zero, Finset.sum_const_zero]

/-- All components of the Einstein tensor of Minkowski spacetime vanish. -/
theorem minkowski_einstein_zero (n : ℕ) (μ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    (minkowski n).einstein μ ν x = 0 := by
  unfold MetricField.einstein
  rw [minkowski_ricci_zero, minkowski_scalarCurvature_zero]
  ring

/-- The Kretschmann scalar invariant of Minkowski spacetime vanishes everywhere. -/
theorem minkowski_kretschmann_zero (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (minkowski n).kretschmann x = 0 := by
  rw [minkowski, DiagonalMetric.kretschmann_diag _ (Set.mem_univ x)]
  simp only [show (minkowskiDiag n).toMetricField = minkowski n from rfl, minkowski_riemann_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]

end PseudoRiemannian
