import PseudoRiemannian.Matter.EnergyConditions.PenroseInitial
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationPullback

/-!
# Boundary acceleration for variations starting on a spacelike surface

Metric compatibility and the defining normality on a surface patch give
the sign of the boundary term. No extension of the null normals off the
surface is necessary.
-/

namespace PseudoRiemannian.Penrose.Surface

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] (L : Surface A S)

local notation "B" => (Fin 2 → ℝ)

/-- A surface parametrization viewed as a map into one metric chart. -/
noncomputable def parametrization (s : S) : Variation 2 4 where
  ambient := A.atlas.chart (L.index s)
  domain := (L.patch s).target
  isOpen_domain := (L.patch s).open_target
  point := A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm
  maps := by
    intro y hy
    rw [← A.target]
    exact (A.coord _).map_source (L.inside s ((L.patch s).map_target hy))

theorem parametrization_regular (s : S) : (L.parametrization s).Regular 2 :=
  contDiffOn_pi.mp (L.regular s)

private theorem central (s : S) : L.patch s s ∈ (L.parametrization s).domain :=
  (L.patch s).map_source (L.centre s)

private theorem param_point (s : S) :
    (L.parametrization s).point (L.patch s s) = L.point s := by
  simp only [parametrization, Function.comp_apply, (L.patch s).left_inv (L.centre s), point]

private theorem param_tangent (s : S) {u : B} (hu : u ∈ (L.patch s).target) (i : Fin 2) :
    (fun ρ => (L.parametrization s).tangent i ρ u) = L.tangent s ((L.patch s).symm u) i := by
  let F := L.parametrization s
  have hd : DifferentiableAt ℝ F.point u :=
    F.differentiableAt_point hu (by norm_num) (L.parametrization_regular s)
  unfold tangent
  rw [(L.patch s).right_inv hu]
  ext ρ
  change fderiv ℝ (fun y => F.point y ρ) u (Pi.single i 1) =
    fderiv ℝ F.point u (Pi.single i 1) ρ
  rw [fderiv_pi (differentiableAt_pi.mp hd)]
  rfl

private theorem param_tangent_centre (s : S) (i : Fin 2) :
    (fun ρ => (L.parametrization s).tangent i ρ (L.patch s s)) = L.tangent s s i := by
  rw [L.param_tangent s (L.central s), (L.patch s).left_inv (L.centre s)]

/-- Covariant acceleration of a coordinate line of the surface patch at its centre. -/
noncomputable def patchAcceleration (s : S) (i : Fin 2) : Fin 4 → ℝ :=
  let F := L.parametrization s
  fun ρ => F.along (fun y ν => F.tangent i ν y) i ρ (L.patch s s)

namespace InitialNormals

variable {L} (I : L.InitialNormals)

private theorem param_along (s : S) (b : Bool) (i : Fin 2) :
    (fun ρ => (L.parametrization s).along (fun y => I.field s b ((L.patch s).symm y))
      i ρ (L.patch s s)) = I.along (s,b) i := by
  have ht (μ : Fin 4) := congrFun (L.param_tangent_centre s i) μ
  ext ρ
  simp only [Variation.along, along, L.param_point, (L.patch s).left_inv (L.centre s),
    ht, Finset.mul_sum]
  refine congrArg (_ + ·) ?_
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  change (A.atlas.chart (L.index s)).christoffel ρ μ ν (L.point s) * _ * _ = _
  rw [mul_comm _ (L.tangent s s i μ), mul_assoc]

/-- Differentiate the orthogonality of k to a surface tangent in the same
direction. The boundary acceleration paired with k is minus the null
second fundamental form on that direction. -/
theorem boundary_acceleration (a : S × Bool) (i : Fin 2) :
    let g := A.atlas.chart (L.index a.1)
    g.inner (L.point a.1) (L.patchAcceleration a.1 i) (I.data.vel a) =
      -g.inner (L.point a.1) (I.along a i) (L.tangent a.1 a.1 i) := by
  rcases a with ⟨s,b⟩
  let F := L.parametrization s
  let z := L.patch s s
  let U := fun y => I.field s b ((L.patch s).symm y)
  let W := fun y ν => F.tangent i ν y
  have hz : z ∈ F.domain := L.central s
  have hg : F.ambient.IsSmooth 1 := fun i j => (A.atlas.smooth_chart (L.index s) i j).of_le (by norm_num)
  have hF : F.Regular 2 := L.parametrization_regular s
  have he : (fun y => F.ambient.inner (F.point y) (U y) (W y)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [F.isOpen_domain.mem_nhds hz] with y hy
    have ht : W y = L.tangent s ((L.patch s).symm y) i := L.param_tangent s hy i
    rw [ht]
    exact I.normal s b _ ((L.patch s).map_target hy) i
  have hc := F.metric_compatibility hz hg (hF.of_le (by norm_num)) (U := U) (V := W)
    (I.diff s b) (F.differentiableAt_tangent hz le_rfl hF i) i
  change partialDeriv i (fun y => F.ambient.inner (F.point y) (U y) (W y)) z =
    F.ambient.inner (F.point z) (fun ρ => F.along U i ρ z) (W z) +
    F.ambient.inner (F.point z) (U z) (L.patchAcceleration s i) at hc
  have hU : U z = I.data.vel (s,b) := by
    simp only [U, z, (L.patch s).left_inv (L.centre s), data]
  have hD : (fun ρ => F.along U i ρ z) = I.along (s,b) i := I.param_along s b i
  have hW : W z = L.tangent s s i := L.param_tangent_centre s i
  have hp : F.point z = L.point s := L.param_point s
  rw [partialDeriv_congr_of_eventuallyEq i he, hU, hD, hW, hp,
    F.ambient.inner_symm (L.point_mem s) (I.data.vel (s,b))] at hc
  have hzero : partialDeriv i (fun _ : B => (0 : ℝ)) z = 0 := by simp [partialDeriv]
  rw [hzero] at hc
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hc.symm)

/-- The sum of the two longitudinal endpoint contributions equals the
negative expansion. Its sign reverses when the initial endpoint is subtracted. -/
theorem boundary_trace (a : S × Bool) :
    (∑ i, (A.atlas.chart (L.index a.1)).inner (L.point a.1)
      (L.patchAcceleration a.1 i) (I.data.vel a)) = -I.expansion a := by
  unfold expansion
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => I.boundary_acceleration a i

end InitialNormals

end PseudoRiemannian.Penrose.Surface
