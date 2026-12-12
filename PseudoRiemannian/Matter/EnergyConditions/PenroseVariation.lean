import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationPullback
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreen
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pointwise second variation of the energy density

A variation in two parameters has velocity T and variation field V.
The objects differentiated below come from an actual map into a metric
chart. At an affinely parametrized central curve we prove

  ∂²ₛ(g(T,T)/2) = g(DₜV,DₜV) + g(R(V,T)V,T) + ∂ₜ g(DₛV,T).

The last term retains the longitudinal acceleration. In particular it
does not silently discard the initial boundary contribution at the surface.
-/

namespace PseudoRiemannian.Penrose.Variation

open Set Filter
open scoped ContDiff Topology

variable {m n : ℕ} (F : Variation m n) {p : Fin m → ℝ}

local notation "W" => (Fin m → ℝ) → Fin n → ℝ

/-- Tangent vector to a coordinate curve of the parameter domain. -/
noncomputable def vel (i : Fin m) : W := fun y ρ => F.tangent i ρ y

/-- Covariant differentiation of a field along the map. -/
noncomputable def D (i : Fin m) (U : W) : W := fun y ρ => F.along U i ρ y

/-- The scalar product pulled back to parameter space. -/
noncomputable def pair (U V : W) (y : Fin m → ℝ) : ℝ :=
  F.ambient.inner (F.point y) (U y) (V y)

theorem pair_diff (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 1)
    (hF : F.Regular 1) {U V : W}
    (hU : ∀ ρ, DifferentiableAt ℝ (fun z => U z ρ) p)
    (hV : ∀ ρ, DifferentiableAt ℝ (fun z => V z ρ) p) :
    DifferentiableAt ℝ (F.pair U V) p := by
  unfold pair MetricField.inner
  refine DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => ?_
  exact (((F.ambient.differentiableAt_val (F.maps hp) le_rfl hg μ ν).comp p
    (F.differentiableAt_point hp le_rfl hF)).fun_mul (hU μ)).fun_mul (hV ν)

theorem pair_deriv (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 1)
    (hF : F.Regular 1) {U V : W}
    (hU : ∀ ρ, DifferentiableAt ℝ (fun z => U z ρ) p)
    (hV : ∀ ρ, DifferentiableAt ℝ (fun z => V z ρ) p) (i : Fin m) :
    partialDeriv i (F.pair U V) p =
      F.pair (F.D i U) V p + F.pair U (F.D i V) p :=
  F.metric_compatibility hp hg hF hU hV i

theorem vel_reg (hF : F.Regular 3) (i : Fin m) (ρ : Fin n) :
    ContDiffOn ℝ 2 (fun z => F.vel i z ρ) F.domain :=
  contDiffOn_partialDeriv i F.isOpen_domain (hF ρ)

theorem dvel_diff (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 2)
    (hF : F.Regular 3) (i j : Fin m) (ρ : Fin n) :
    DifferentiableAt ℝ (fun z => F.D i (F.vel j) z ρ) p := by
  have hd := F.differentiableAt_point hp (by norm_num) hF
  have hv := F.differentiableAt_tangent hp (by norm_num) hF
  unfold D along
  refine (differentiableAt_partialDeriv i F.isOpen_domain hp le_rfl
    (F.vel_reg hF j ρ)).fun_add ?_
  refine DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => ?_
  exact (((F.ambient.differentiableAt_christoffel (F.maps hp) hg ρ μ ν).comp p hd).fun_mul
    (hv i μ)).fun_mul (hv j ν)

/-- Half the squared speed along the t curves. -/
noncomputable def energy (t : Fin m) (y : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * F.pair (F.vel t) (F.vel t) y

private theorem energy_diff (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 1)
    (hF : F.Regular 2) (t : Fin m) :
    DifferentiableAt ℝ (F.energy t) p :=
  (F.pair_diff hp hg (hF.of_le (by norm_num))
    (U := F.vel t) (V := F.vel t)
    (F.differentiableAt_tangent hp le_rfl hF t)
    (F.differentiableAt_tangent hp le_rfl hF t)).const_mul _

/-- First variation of half the squared speed. -/
theorem first_variation (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 1)
    (hF : F.Regular 2) (t s : Fin m) :
    partialDeriv s (F.energy t) p = F.pair (F.D t (F.vel s)) (F.vel t) p := by
  have hd : ∀ ρ, DifferentiableAt ℝ (fun z => F.vel t z ρ) p :=
    F.differentiableAt_tangent hp le_rfl hF t
  have he : F.D s (F.vel t) p = F.D t (F.vel s) p := funext (F.torsion hp hF s t)
  have h1 := hF.of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num)
  unfold energy
  rw [partialDeriv_const_mul s _ (F.pair_diff hp hg h1 hd hd), F.pair_deriv hp hg h1 hd hd]
  unfold pair
  rw [he, F.ambient.inner_symm (F.maps hp) (F.vel t p) _]
  ring

/-- Ambient curvature commutator acting on V, with arguments V and T. -/
noncomputable def commTerm (t s : Fin m) (p : Fin m → ℝ) (α : Fin n) : ℝ :=
  ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
    F.ambient.riemann α ν ρ σ (F.point p) * F.vel s p ν * F.vel s p ρ * F.vel t p σ

private theorem first_diff (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 2)
    (hF : F.Regular 3) (t s : Fin m) :
    DifferentiableAt ℝ (F.pair (F.D t (F.vel s)) (F.vel t)) p :=
  F.pair_diff hp (fun μ ν => (hg μ ν).of_le (by norm_num)) (hF.of_le (by norm_num))
    (F.dvel_diff hp hg hF t s) (F.differentiableAt_tangent hp (by norm_num) hF t)

/-- The second variation formula at any point with zero t acceleration.
No sign of this derivative is postulated. -/
theorem second_variation (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 2)
    (hF : F.Regular 3) (t s : Fin m) (hgeo : F.D t (F.vel t) p = 0) :
    partialDeriv s (partialDeriv s (F.energy t)) p =
      F.pair (F.D t (F.vel s)) (F.D t (F.vel s)) p +
      F.ambient.inner (F.point p) (F.commTerm t s p) (F.vel t p) +
      partialDeriv t (F.pair (F.D s (F.vel s)) (F.vel t)) p := by
  have hg1 : F.ambient.IsSmooth 1 := fun μ ν => (hg μ ν).of_le (by norm_num)
  have h1 : F.Regular 1 := hF.of_le (by norm_num)
  have h2 : F.Regular 2 := hF.of_le (by norm_num)
  have hfirst : partialDeriv s (F.energy t) =ᶠ[𝓝 p] F.pair (F.D t (F.vel s)) (F.vel t) := by
    filter_upwards [F.isOpen_domain.mem_nhds hp] with y hy
    exact F.first_variation hy hg1 h2 t s
  have hd : ∀ ρ, DifferentiableAt ℝ (fun z => F.vel t z ρ) p :=
    F.differentiableAt_tangent hp le_rfl h2 t
  have he : F.D s (F.vel t) p = F.D t (F.vel s) p := funext (F.torsion hp h2 s t)
  have hcomm : F.D s (F.D t (F.vel s)) p =
      (fun α => F.commTerm t s p α + F.D t (F.D s (F.vel s)) p α) := by
    ext α
    exact sub_eq_iff_eq_add.mp (F.commutator hp hg h2 (V := F.vel s) (F.vel_reg hF s) s t α)
  rw [partialDeriv_congr_of_eventuallyEq s hfirst,
    F.pair_deriv hp hg1 h1 (F.dvel_diff hp hg hF t s) hd s,
    F.pair_deriv hp hg1 h1 (F.dvel_diff hp hg hF s s) hd t]
  unfold pair
  rw [he, hgeo, hcomm, F.ambient.inner_add_left]
  have hz : F.ambient.inner (F.point p) (F.D s (F.vel s) p) 0 = 0 := by
    simp [MetricField.inner]
  rw [hz]
  ring



section Slices

variable (G : Variation 2 4) {r u : ℝ}

/-- The ε and time directions are independent even when the image is singular. -/
theorem row (r u : ℝ) :
    HasDerivAt (fun v : ℝ => (![r,v] : Fin 2 → ℝ)) (Pi.single 1 1) u := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [Pi.single_apply] using hasDerivAt_const u r
  · simpa [Pi.single_apply] using hasDerivAt_id' u

theorem col (r u : ℝ) :
    HasDerivAt (fun v : ℝ => (![v,u] : Fin 2 → ℝ)) (Pi.single 0 1) r := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [Pi.single_apply] using hasDerivAt_id' r
  · simpa [Pi.single_apply] using hasDerivAt_const r u

/-- First ε derivative of the unintegrated geometric energy. -/
theorem energy_slice (hp : ![r,u] ∈ G.domain)
    (hg : G.ambient.IsSmooth 2) (hG : G.Regular 3) :
    HasDerivAt (fun v => G.energy 0 ![r,v])
      (G.pair (G.D 0 (G.vel 1)) (G.vel 0) ![r,u]) u := by
  have hg1 : G.ambient.IsSmooth 1 := fun μ ν => (hg μ ν).of_le (by norm_num)
  have h2 : G.Regular 2 := hG.of_le (by norm_num)
  rw [← G.first_variation hp hg1 h2 0 1]
  exact (G.energy_diff hp hg1 h2 0).hasFDerivAt.comp_hasDerivAt u (row r u)

/-- The longitudinal part of the variation acceleration at ε = 0. -/
noncomputable def longitudinal (r : ℝ) : ℝ :=
  G.pair (G.D 1 (G.vel 1)) (G.vel 0) ![r,0]

/-- Differentiability of the boundary primitive along the central curve. -/
theorem longitudinal_deriv (hp : ![r,0] ∈ G.domain)
    (hg : G.ambient.IsSmooth 2) (hG : G.Regular 3) :
    HasDerivAt G.longitudinal
      (partialDeriv 0 (G.pair (G.D 1 (G.vel 1)) (G.vel 0)) ![r,0]) r := by
  have hg1 : G.ambient.IsSmooth 1 := fun μ ν => (hg μ ν).of_le (by norm_num)
  have hd := G.pair_diff hp hg1 (hG.of_le (by norm_num))
    (U := G.D 1 (G.vel 1)) (V := G.vel 0)
    (G.dvel_diff hp hg hG 1 1) (G.differentiableAt_tangent hp (by norm_num) hG 0)
  exact hd.hasFDerivAt.comp_hasDerivAt r (col r 0)

/-- Second ε derivative at 0, with the screen tidal term carrying a minus sign. -/
theorem energy_second (hp : ![r,0] ∈ G.domain)
    (hg : G.ambient.IsSmooth 2) (hG : G.Regular 3) (hgeo : G.D 0 (G.vel 0) ![r,0] = 0) :
    HasDerivAt (fun u => deriv (fun v => G.energy 0 ![r,v]) u)
      (G.pair (G.D 0 (G.vel 1)) (G.D 0 (G.vel 1)) ![r,0] -
        G.ambient.screenTidal (G.point ![r,0]) (G.vel 0 ![r,0])
          (G.vel 1 ![r,0]) (G.vel 1 ![r,0]) + deriv G.longitudinal r) 0 := by
  have hg1 : G.ambient.IsSmooth 1 := fun μ ν => (hg μ ν).of_le (by norm_num)
  have h2 : G.Regular 2 := hG.of_le (by norm_num)
  have hfirst : partialDeriv 1 (G.energy 0) =ᶠ[𝓝 (![r,0] : Fin 2 → ℝ)]
      G.pair (G.D 0 (G.vel 1)) (G.vel 0) := by
    filter_upwards [G.isOpen_domain.mem_nhds hp] with y hy
    exact G.first_variation hy hg1 h2 0 1
  have hcomm : G.ambient.inner (G.point ![r,0]) (G.commTerm 0 1 ![r,0]) (G.vel 0 ![r,0]) =
      -G.ambient.screenTidal (G.point ![r,0]) (G.vel 0 ![r,0])
          (G.vel 1 ![r,0]) (G.vel 1 ![r,0]) :=
    G.ambient.curvatureOp_self_tidal (G.maps hp) hg (G.vel 0 ![r,0]) (G.vel 1 ![r,0])
  rw [sub_eq_add_neg, ← hcomm, (G.longitudinal_deriv hp hg hG).deriv,
    ← G.second_variation hp hg hG 0 1 hgeo, partialDeriv_congr_of_eventuallyEq 1 hfirst]
  have hd := (G.first_diff hp hg hG 0 1).hasFDerivAt.comp_hasDerivAt 0 (row r 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(row r 0).continuousAt (G.isOpen_domain.mem_nhds hp)] with u hu
  exact (G.energy_slice hu hg hG).deriv

end Slices

end PseudoRiemannian.Penrose.Variation
