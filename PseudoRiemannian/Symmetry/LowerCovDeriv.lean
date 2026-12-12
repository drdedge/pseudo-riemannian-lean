import PseudoRiemannian.Basic.CovariantDeriv

/-!
# Inverse-free covariant derivatives

For explicit metrics the matrix inverse is the expensive part of every Christoffel computation.
If a `(0, 2)` tensor `T` is supplied together with *mixed* versions `L, R` satisfying
`g_{de} L^e_b = T_{db}` and `g_{de} R^e_a = T_{ad}` (explicit index raisings), then the covariant
derivative only needs the Christoffel symbols of the first kind, i.e. partial derivatives of `g`:

`∇_c T_{ab} = ∂_c T_{ab} - Γ_{e,ca} L^e_b - Γ_{e,cb} R^e_a`.

For a symmetric `T` one may take `R = L`; for an antisymmetric `T`, `R = -L`.
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Contracting `Γ^ρ_{μν}` with a lowered mixed tensor gives the first-kind symbols:
if `g_{ρe} M^e_b = T_{ρb}` then `∑ ρ, Γ^ρ_{μν} T_{ρb} = ∑ e, Γ_{e,μν} M^e_b`. -/
theorem sum_christoffel_mul_of_lower {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {T : Fin n → Fin n → ℝ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ d b : Fin n, ∑ e : Fin n, g.val x d e * M e b = T d b) (μ ν b : Fin n) :
    ∑ ρ : Fin n, g.christoffel ρ μ ν x * T ρ b =
      ∑ e : Fin n, g.christoffelLower e μ ν x * M e b := by
  simp_rw [← hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← g.sum_val_mul_christoffel hx e μ ν, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [g.symm_apply hx ρ e]
  ring

/-- **Inverse-free covariant derivative of a `(0, 2)` tensor.** If `g_{de} L^e_b = T_{db}` and
`g_{de} R^e_a = T_{ad}` at `x`, then
`∇_c T_{ab} = ∂_c T_{ab} - ∑ e, Γ_{e,ca} L^e_b - ∑ e, Γ_{e,cb} R^e_a`. -/
theorem covDerivTensor02_eq_lower {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {T : (Fin n → ℝ) → Fin n → Fin n → ℝ} {L R : Fin n → Fin n → ℝ}
    (hL : ∀ d b : Fin n, ∑ e : Fin n, g.val x d e * L e b = T x d b)
    (hR : ∀ d a : Fin n, ∑ e : Fin n, g.val x d e * R e a = T x a d) (c a b : Fin n) :
    g.covDerivTensor02 T c a b x =
      partialDeriv c (fun y => T y a b) x -
        ∑ e : Fin n, g.christoffelLower e c a x * L e b -
        ∑ e : Fin n, g.christoffelLower e c b x * R e a := by
  unfold covDerivTensor02
  rw [g.sum_christoffel_mul_of_lower hx (T := fun d b => T x d b) hL c a b,
    g.sum_christoffel_mul_of_lower hx (T := fun d a => T x a d) hR c b a]

end MetricField

end PseudoRiemannian
