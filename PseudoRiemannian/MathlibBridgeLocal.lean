import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.MathlibBridgeMetric
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Levi-Civita coefficients on an open positive-definite chart

At any point choose an ambient metric with the same germ. Its Mathlib connection
then computes the coordinate Christoffel symbols throughout a neighborhood. This
construction does not require the original metric to extend across its boundary.
-/

namespace PseudoRiemannian.MetricField

open Bundle CovariantDerivative Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} (g : MetricField n)

local notation "V" => (Fin n → ℝ)
local notation "I₀" => 𝓘(ℝ, V)

/-- Extend a positive definite chart metric near a fixed point, without requiring it
to have any regularity at the chart boundary. A bump interpolates between the identity
and the constant map to `x` inside a convex ball. Only its values are used to sample
the matrix field, so no derivative of this interpolation enters the new coefficients. -/
theorem exists_positive_extension (hg : g.IsSmooth 1)
    (hp : ∀ y ∈ g.domain, (g.val y).PosDef) {x : V} (hx : x ∈ g.domain) :
    ∃ G : MetricField n, G.domain = Set.univ ∧ G.IsSmooth 1 ∧
      (∀ y, (G.val y).PosDef) ∧ G.val =ᶠ[𝓝 x] g.val := by
  obtain ⟨d, hd, hdU⟩ := Euclidean.nhds_basis_ball.mem_iff.mp (g.isOpen_domain.mem_nhds hx)
  let c : ContDiffBump (toEuclidean x) := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  let f : V → ℝ := c ∘ toEuclidean
  have hf : ContDiff ℝ 1 f := c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  let r (y : V) := (1 - f y) • x + f y • y
  have hr : ContDiff ℝ 1 r :=
    ((contDiff_const.sub hf).smul contDiff_const).add (hf.smul contDiff_id)
  have hrU (y : V) : r y ∈ g.domain := by
    by_cases h : f y = 0
    · simpa [r, h] using hx
    have hy : toEuclidean y ∈ Function.support c := h
    rw [c.support_eq] at hy
    apply hdU
    rw [Euclidean.ball_eq_preimage, Set.mem_preimage]
    unfold r
    rw [map_add, map_smul, map_smul]
    exact convex_ball _ _ (Metric.mem_ball_self hd) hy
      (sub_nonneg.mpr c.le_one) c.nonneg (sub_add_cancel _ _)
  let G : MetricField n :=
    { domain := Set.univ
      isOpen_domain := isOpen_univ
      val := fun y ↦ g.val (r y)
      symm := fun y _ ↦ g.symm _ (hrU y)
      det_ne_zero := fun y _ ↦ g.det_ne_zero _ (hrU y) }
  refine ⟨G, rfl, fun i j ↦ ((hg i j).comp_contDiff hr hrU).contDiffOn,
    fun y ↦ hp _ (hrU y), ?_⟩
  filter_upwards [Euclidean.closedBall_mem_nhds (x := x) c.rIn_pos] with y hy
  have h : f y = 1 := c.one_of_mem_closedBall hy
  change g.val (r y) = g.val y
  simp [r, h]

/-- At each point of the chart, a global positive definite metric agrees locally
with the input, and its Mathlib Levi-Civita connection has the required coefficients
on that same neighborhood. No ambient metric is assumed. -/
theorem exists_local_leviCivitaConnection (hg : g.IsSmooth 1)
    (hp : ∀ y ∈ g.domain, (g.val y).PosDef) {x : V} (hx : x ∈ g.domain) :
    ∃ (G : MetricField n) (hu : G.domain = Set.univ) (hG : G.IsSmooth 1)
      (hpos : ∀ y, (G.val y).PosDef),
      letI := G.toRiemannianBundle hu hG hpos
      letI := G.isContMDiffRiemannianBundle hu hG hpos
      ∀ᶠ y in 𝓝 x, y ∈ g.domain ∧ G.val y = g.val y ∧ (∀ ρ μ ν : Fin n,
        NormedSpace.fromTangentSpace (𝕜 := ℝ) y
          (leviCivitaConnection I₀ V (coordinateField ν) y (coordinateField μ y)) ρ =
          g.christoffel ρ μ ν y) ∧
        ∀ W : V → V, (∀ i, DifferentiableAt ℝ (fun z => W z i) y) → ∀ μ ρ : Fin n,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) y
            (leviCivitaConnection I₀ V
              (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (W z))
              y (coordinateField μ y)) ρ = g.covDerivVector W μ ρ y := by
  obtain ⟨G, hu, hG, hpos, heq⟩ := g.exists_positive_extension hg hp hx
  obtain ⟨U, hsub, hU, hxU⟩ := mem_nhds_iff.mp heq
  have hval : ∀ z ∈ U, G.val z = g.val z := fun _ hz => hsub hz
  refine ⟨G, hu, hG, hpos, ?_⟩
  filter_upwards [hU.mem_nhds hxU, g.isOpen_domain.mem_nhds hx] with y hy hyd
  have hΓ := christoffel_eq_of_eqOn (g₁ := G) (g₂ := g) hU hy hval
  refine ⟨hyd, hval y hy, fun ρ μ ν => ?_, fun W hW μ ρ => ?_⟩
  · exact (G.induced_leviCivitaConnection_eq_christoffel hu hG hpos y ρ μ ν).trans
      (hΓ ρ μ ν)
  · refine (G.induced_leviCivitaConnection_eq_covDerivVector hu hG hpos y W hW μ ρ).trans ?_
    simp only [covDerivVector, hΓ]

end PseudoRiemannian.MetricField
