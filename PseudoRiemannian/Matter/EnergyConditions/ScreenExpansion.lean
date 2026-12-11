import PseudoRiemannian.Matter.EnergyConditions.Singularity
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Four-dimensional null expansion as a screen trace

At a point, a pair of transverse null normals and two orthonormal spacelike
vectors perpendicular to both give a basis. Interchanging and normalizing
the two null rows gives the dual basis after lowering the indices. The
matrix trace splits into two null terms and the trace on the spacelike
screen. For an affine geodesic field with symmetric lowered covariant
derivative, both null terms vanish.
-/

namespace PseudoRiemannian.MetricField

open scoped Matrix

local notation "V" => (Fin 4 → ℝ)

variable (g : MetricField 4) {x : V}

private noncomputable def dualColumns (x : V) (D : Fin 4 → V) (c : V) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ρ j => (∑ σ, g.val x ρ σ * D j σ) / c j

private theorem dualColumns_mul (x : V) (D : Fin 4 → V) (c : V)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * g.dualColumns x D c) i j = g.inner x (A i) (D j) / c j := by
  simp only [Matrix.mul_apply, dualColumns, Matrix.of_apply, inner,
    ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- Decompose the trace of a linear map into two null and two spacelike
contributions. The row convention is `B μ ρ` for input μ and output ρ.
Completeness of the four vectors follows from the given Gram relations. -/
theorem trace_eq_null_screen (hx : x ∈ g.domain)
    (u v : V) (E : Fin 2 → V)
    (hu : g.IsNull x u) (hv : g.IsNull x v) (huv : g.inner x u v ≠ 0)
    (huE : ∀ i, g.inner x u (E i) = 0) (hvE : ∀ i, g.inner x v (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B.trace =
      g.inner x (fun ρ => ∑ μ, u μ * B μ ρ) v / g.inner x u v +
      g.inner x (fun ρ => ∑ μ, v μ * B μ ρ) u / g.inner x u v +
      ∑ i, g.inner x (fun ρ => ∑ μ, E i μ * B μ ρ) (E i) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![u, v, E 0, E 1]
  let D : Fin 4 → V := ![v, u, E 0, E 1]
  let c : V := ![g.inner x u v, g.inner x u v, 1, 1]
  have hA (i : Fin 4) : A i = ![u, v, E 0, E 1] i := rfl
  have hvu := g.inner_symm hx v u
  have hEu (i : Fin 2) := (g.inner_symm hx (E i) u).trans (huE i)
  have hEv (i : Fin 2) := (g.inner_symm hx (E i) v).trans (hvE i)
  unfold IsNull at hu hv
  have hAB : A * g.dualColumns x D c = 1 := by
    ext i j
    rw [dualColumns_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hA, D, c, hu, hv, hvu, huE, hvE, hEu, hEv, hE, div_self huv]
  have hBA : g.dualColumns x D c * A = 1 := mul_eq_one_comm.mp hAB
  have ht : (A * B * g.dualColumns x D c).trace = B.trace := by
    rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul]
  rw [← ht, Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, dualColumns_mul]
  rw [← add_assoc, show c 2 = 1 from rfl, show c 3 = 1 from rfl, div_one, div_one]
  rfl

private theorem screen_pairing (hx : x ∈ g.domain)
    (k : V → V) (u v : V) :
    g.inner x (fun ρ => ∑ μ, u μ * g.covDerivVector k μ ρ x) v =
      ∑ α, ∑ β, v α * u β * ∑ ρ, g.val x α ρ * g.covDerivVector k β ρ x := by
  rw [g.inner_symm hx]
  unfold inner
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ρ _ => ?_
  ring

/-- The optical expansion equals the trace of the null second fundamental form
on an orthonormal screen perpendicular to the two null normals. Symmetry and
the affine geodesic equation already imply that both missing contractions vanish. -/
theorem nullExpansion_eq_screenTrace (hx : x ∈ g.domain)
    {k : V → V} (hk : g.IsTwistFreeAffineNullCongruence k)
    (l : V) (E : Fin 2 → V) (hl : g.IsNull x l)
    (hkl : g.inner x (k x) l ≠ 0)
    (hkE : ∀ i, g.inner x (k x) (E i) = 0) (hlE : ∀ i, g.inner x l (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) :
    g.nullExpansion k x =
      ∑ i : Fin 2, g.inner x (fun ρ => ∑ μ : Fin 4, E i μ * g.covDerivVector k μ ρ x) (E i) := by
  have h₁ : g.inner x (fun ρ => ∑ μ, k x μ * g.covDerivVector k μ ρ x) l = 0 := by
    simp [inner, hk.geodesic x hx]
  have h₂ : g.inner x (fun ρ => ∑ μ, l μ * g.covDerivVector k μ ρ x) (k x) = 0 := by
    rw [← h₁, g.screen_pairing hx, g.screen_pairing hx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hk.twist_free x hx α β, mul_comm (k x α)]
  have ht := g.trace_eq_null_screen hx (k x) l E (hk.null x hx) hl hkl hkE hlE hE
    (Matrix.of fun μ ρ => g.covDerivVector k μ ρ x)
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, h₁, h₂,
    zero_div, zero_add, nullExpansion] using ht

end PseudoRiemannian.MetricField
