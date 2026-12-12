import PseudoRiemannian.Matter.EnergyConditions.SingularityWitnesses
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Trace

/-!
# Compact trapped spheres in the Schwarzschild interior

Use the product of Mathlib's unit two-sphere with the time and radius coordinates.
The angular metric comes from the differential of the sphere's inclusion into
Euclidean three-space. Inward radial null normals vary the angular metric by
a scalar, so their second fundamental forms and traces need no choice of angular
frame. This model includes both poles. The assertions about the spacetime
metric are on the open region 0 < r < 2M, with −∂ᵣ chosen as future.

The geometric endpoint is `RoundSphere.schwarzschild_trapped_sphere`.
It describes a surface and its initial data, without asserting a causal
boundary or geodesic incompleteness theorem.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module
noncomputable section
namespace PseudoRiemannian.RoundSphere

/-- Euclidean ambient space of the angular sphere. -/
abbrev E := EuclideanSpace ℝ (Fin 3)
/-- The full unit sphere, with its smooth manifold structure. -/
abbrev Ω := ↥(sphere (0 : E) 1)
local notation "𝓑" => 𝓘(ℝ, ℝ × ℝ)
local notation "𝓜" => ModelWithCorners.prod (𝓡 2) 𝓑
/-- Angular tangent plane at a point of the unit sphere. -/
abbrev T (n : Ω) := TangentSpace (𝓡 2) n
/-- Inclusion at constant time and radius. -/
def fibre (t r : ℝ) (n : Ω) : Ω × (ℝ × ℝ) := (n, t,r)

theorem fibre_smooth (t r : ℝ) : ContMDiff (𝓡 2) 𝓜 ∞ (fibre t r) :=
  contMDiff_id.prodMk contMDiff_const

theorem fibre_embedding (t r : ℝ) : Topology.IsClosedEmbedding (fibre t r) :=
  (fibre_smooth t r).continuous.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)

theorem fibre_compact (t r : ℝ) : IsCompact (Set.range (fibre t r)) :=
  isCompact_range (fibre_smooth t r).continuous

theorem sphere_nonempty : Nonempty Ω :=
  ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩⟩

theorem fibre_deriv (t r : ℝ) (n : Ω) (v : T n) :
    mfderiv (𝓡 2) 𝓜 (fibre t r) n v =
      (show TangentSpace 𝓜 (fibre t r n) from (v, (0 : ℝ), (0 : ℝ))) := by
  have h := mfderiv_prodMk (x := n) (f := id) (g := fun _ : Ω => (t,r))
    (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓑) mdifferentiableAt_id mdifferentiableAt_const
  rw [mfderiv_id, mfderiv_const] at h
  exact DFunLike.congr_fun h v

theorem fibre_injective_deriv (t r : ℝ) (n : Ω) :
    Function.Injective (mfderiv (𝓡 2) 𝓜 (fibre t r) n) := by
  intro v w h
  rw [fibre_deriv, fibre_deriv] at h
  exact congrArg (fun z : T n × (ℝ × ℝ) => z.1) h

theorem tangent_rank (n : Ω) : finrank ℝ (T n) = 2 := by
  exact finrank_euclideanSpace_fin

theorem ambient_rank (x : Ω × (ℝ × ℝ)) : finrank ℝ (TangentSpace 𝓜 x) = 4 := by
  change finrank ℝ (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) = 4
  simp [Module.finrank_prod]

/-- Pullback of the Euclidean scalar product under the sphere inclusion. -/
def unitMetric (n : Ω) (u v : T n) : ℝ :=
  ⟪mvfderiv (𝓡 2) ((↑) : Ω → E) n u, mvfderiv (𝓡 2) ((↑) : Ω → E) n v⟫

theorem unitMetric_pos (n : Ω) {u : T n} (hu : u ≠ 0) : 0 < unitMetric n u u := by
  have : Fact (finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  apply real_inner_self_pos.mpr
  intro h
  exact hu (injective_mvfderiv_subtypeVal_sphere (n := 2) n (h.trans (map_zero _).symm))

/-- The Schwarzschild product metric on angular, time and radial components.
Only points with 0 < r < 2M are used for trappedness. -/
def metric (M r : ℝ) (n : Ω) (v w : T n × (ℝ × ℝ)) : ℝ :=
  r ^ 2 * unitMetric n v.1 w.1 - (1 - 2 * M / r) * v.2.1 * w.2.1 +
    (1 - 2 * M / r)⁻¹ * v.2.2 * w.2.2

/-- Induced metric of the round fibre of areal radius r. -/
def induced (r : ℝ) (n : Ω) (u v : T n) : ℝ := r ^ 2 * unitMetric n u v

theorem metric_fibre (M t r : ℝ) (n : Ω) (u v : T n) :
    metric M r n (mfderiv (𝓡 2) 𝓜 (fibre t r) n u) (mfderiv (𝓡 2) 𝓜 (fibre t r) n v) =
      induced r n u v := by
  rw [fibre_deriv, fibre_deriv]
  simp [metric, induced]

theorem induced_pos {r : ℝ} (hr : 0 < r) (n : Ω) {u : T n} (hu : u ≠ 0) :
    0 < induced r n u u :=
  mul_pos (sq_pos_of_pos hr) (unitMetric_pos n hu)

/-- Time orientation in the black-hole region, pointing towards decreasing r. -/
def future (n : Ω) : T n × (ℝ × ℝ) := (0, 0, -1)

/-- Two radial lifts, with radial velocity normalized to minus one. -/
def normal (M r s : ℝ) (n : Ω) : T n × (ℝ × ℝ) :=
  (0, s * (1 - 2 * M / r)⁻¹, -1)

theorem lapse_neg {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) :
    1 - 2 * M / r < 0 :=
  sub_neg.mpr ((one_lt_div hr).mpr hM)

theorem metric_radial (M r s t : ℝ) (n : Ω) :
    metric M r n (normal M r s n) (normal M r t n) =
      (1 - s * t) * (1 - 2 * M / r)⁻¹ := by
  simp [metric, normal, unitMetric]
  by_cases h : 1 - 2 * M / r = 0
  · simp [h]
  · field_simp
    ring

theorem future_timelike {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) (n : Ω) :
    metric M r n (future n) (future n) < 0 := by
  simpa [metric, future, unitMetric] using inv_lt_zero.mpr (lapse_neg hr hM)

theorem normal_future {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) (s : ℝ) (n : Ω) :
    metric M r n (future n) (normal M r s n) < 0 := by
  simpa [metric, future, normal, unitMetric] using inv_lt_zero.mpr (lapse_neg hr hM)

theorem normal_null (M r : ℝ) {s : ℝ} (hs : s ^ 2 = 1) (n : Ω) :
    metric M r n (normal M r s n) (normal M r s n) = 0 := by
  rw [metric_radial, ← sq, hs, sub_self, zero_mul]

theorem normal_orthogonal (M t r s : ℝ) (n : Ω) (u : T n) :
    metric M r n (normal M r s n) (mfderiv (𝓡 2) 𝓜 (fibre t r) n u) = 0 := by
  rw [fibre_deriv]
  simp [metric, normal, unitMetric]

theorem normals_transverse {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) (n : Ω) :
    metric M r n (normal M r (-1) n) (normal M r 1 n) < 0 := by
  rw [metric_radial]
  exact mul_neg_of_pos_of_neg (by norm_num) (inv_lt_zero.mpr (lapse_neg hr hM))

/-- For a radial normal, the angular basis is transported by fixing the sphere
label. Its second fundamental form is half the first variation of the induced
metric along the given normal. The time coefficient drops out by stationarity. -/
def secondForm (r : ℝ) (n : Ω) (k : T n × (ℝ × ℝ)) (u v : T n) : ℝ :=
  deriv (fun l : ℝ => induced (r + l * k.2.2) n u v) 0 / 2

theorem secondForm_eq (r : ℝ) (n : Ω) (k : T n × (ℝ × ℝ)) (u v : T n) :
    secondForm r n k u v = r * k.2.2 * unitMetric n u v := by
  have h : HasDerivAt (fun l : ℝ => r + l * k.2.2) k.2.2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const k.2.2).const_add r
  unfold secondForm induced
  have hd : HasDerivAt (fun l : ℝ => (r + l * k.2.2) ^ 2 * unitMetric n u v)
      _ 0 := (h.pow 2).mul_const (unitMetric n u v)
  rw [hd.deriv]
  ring

/-- The raised second fundamental form is determined by the first variation
of the metric on the angular tangent plane. -/
def shape (r : ℝ) (n : Ω) (k : T n × (ℝ × ℝ)) : Module.End ℝ (T n) :=
  (k.2.2 / r) • LinearMap.id

theorem shape_spec {r : ℝ} (hr : 0 < r) (n : Ω) (k : T n × (ℝ × ℝ)) (u v : T n) :
    induced r n (shape r n k u) v = secondForm r n k u v := by
  rw [secondForm_eq]
  simp only [induced, shape, LinearMap.smul_apply, LinearMap.id_apply, unitMetric,
    map_smul, real_inner_smul_left]
  field_simp

/-- Expansion on the surface is the two-dimensional trace, computed without
extending the normal to an arbitrary vector field off the surface. -/
def expansion (r : ℝ) (n : Ω) (k : T n × (ℝ × ℝ)) : ℝ :=
  LinearMap.trace ℝ (T n) (shape r n k)

theorem expansion_normal (M r s : ℝ) (n : Ω) :
    expansion r n (normal M r s n) = -2 / r := by
  unfold expansion shape
  rw [map_smul, LinearMap.trace_id, tangent_rank]
  simp [normal, smul_eq_mul]
  ring

/-- On the Schwarzschild coordinate domain, the trace intrinsic to the surface
is exactly the four-dimensional expansion of the radial affine congruence. -/
theorem expansion_eq_chart {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M)
    (s : ℝ) (n : Ω) :
    expansion (x 1) n (normal M (x 1) s n) =
      (schwarzschild M).nullExpansion (schwarzschildNull M s) x := by
  rw [expansion_normal, schwarzschildNull_expansion M s hx]

/-- Every future normal has decreasing radius. The future condition uses the
timelike vector −∂ᵣ. This implication holds even without assuming nullity. -/
theorem future_radius_neg {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) {n : Ω}
    {k : T n × (ℝ × ℝ)} (h : metric M r n (future n) k < 0) :
    k.2.2 < 0 := by
  have hh : -(1 - 2*M/r)⁻¹ * k.2.2 < 0 := by
    simpa [metric, future, unitMetric] using h
  exact neg_of_mul_neg_right hh (neg_nonneg.mpr (inv_lt_zero.mpr (lapse_neg hr hM)).le)

/-- After normalizing by kʳ = −1 there are exactly two null normals. -/
theorem normal_exhaustion {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) {n : Ω}
    {k : T n × (ℝ × ℝ)} (hk : k.2.2 = -1)
    (ho : ∀ u : T n, metric M r n k (u, 0, 0) = 0)
    (hn : metric M r n k k = 0) :
    k = normal M r (-1) n ∨ k = normal M r 1 n := by
  have hzero : k.1 = 0 := by
    by_contra hne
    have h := induced_pos hr n hne
    exact h.ne' (by simpa [induced, metric] using ho k.1)
  let s := k.2.1 * (1 - 2 * M / r)
  have hf : 1 - 2*M/r ≠ 0 := (lapse_neg hr hM).ne
  have hrep : k = normal M r s n := by
    apply Prod.ext hzero
    exact Prod.ext (by simp [normal, s, hf]) hk
  rw [hrep, metric_radial] at hn
  have hs : 1 - s * s = 0 := (mul_eq_zero.mp hn).resolve_right (inv_ne_zero hf)
  have hs' : (s + 1) * (s - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hs' with h | h
  · left
    rwa [show s = -1 by linarith] at hrep
  · right
    rwa [show s = 1 by linarith] at hrep

/-- Every future radial normal, regardless of normalization, has negative
expansion on the black-hole side. -/
theorem future_expansion_neg {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) {n : Ω}
    {k : T n × (ℝ × ℝ)} (h : metric M r n (future n) k < 0) :
    expansion r n k < 0 := by
  unfold expansion shape
  rw [map_smul, LinearMap.trace_id, tangent_rank, smul_eq_mul]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (future_radius_neg hr hM h) hr)
    (by norm_num)

/-- The two unit-radial-velocity null normals at each point form a compact
parameter space. This choice retains both sheets without choosing angular
coordinates. -/
abbrev NormalData := Ω × Bool

def initialExpansion (M r : ℝ) (p : NormalData) : ℝ :=
  expansion r p.1 (normal M r (if p.2 then 1 else -1) p.1)

theorem compact_negative_initial_data (M : ℝ) {r : ℝ} (hr : 0 < r) :
    CompactSpace NormalData ∧ Nonempty NormalData ∧ Continuous (initialExpansion M r) ∧
      ∀ p, initialExpansion M r p = -2 / r ∧ initialExpansion M r p < 0 := by
  have h : initialExpansion M r = fun _ => -2 / r :=
    funext fun _ => expansion_normal _ _ _ _
  rw [h]
  let ⟨n⟩ := sphere_nonempty
  exact ⟨inferInstance, ⟨(n, false)⟩, continuous_const, fun _ =>
    ⟨rfl, div_neg_of_neg_of_pos (by norm_num) hr⟩⟩

/-- On the orthogonal complement of the chosen timelike vector the spacetime
metric is positive definite, fixing Lorentzian signature on the interior. -/
theorem metric_pos_perp {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) {n : Ω}
    {v : T n × (ℝ × ℝ)} (hv : v ≠ 0) (h : metric M r n (future n) v = 0) :
    0 < metric M r n v v := by
  have hf := lapse_neg hr hM
  have hrad : v.2.2 = 0 := by
    have hz : -(1 - 2 * M / r)⁻¹ * v.2.2 = 0 := by
      simpa [metric, future, unitMetric] using h
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (inv_ne_zero hf.ne))
  rw [metric, hrad, mul_zero, add_zero, mul_assoc (1 - 2 * M / r), ← sq]
  by_cases ha : v.1 = 0
  · have ht : v.2.1 ≠ 0 := by
      intro ht
      exact hv (Prod.ext ha (Prod.ext ht hrad))
    simp only [ha, unitMetric, map_zero, inner_zero_right, mul_zero, zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hf (sq_pos_of_ne_zero ht))
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hf.le (sq_nonneg _)).trans_lt
      (induced_pos hr n ha))

/-- Trappedness specialized to product fibres. The two angular directions are
the image of the actual differential of the fibre inclusion. The expansion
is the trace of the raised first variation on that tangent plane. -/
structure IsTrapped (M t r : ℝ) : Prop where
  nonempty : Nonempty Ω
  compact : IsCompact (Set.range (fibre t r))
  embedding : Topology.IsClosedEmbedding (fibre t r)
  smooth : ContMDiff (𝓡 2) 𝓜 ∞ (fibre t r)
  immersion : ∀ n, Function.Injective (mfderiv (𝓡 2) 𝓜 (fibre t r) n)
  rank : ∀ n, finrank ℝ (T n) = 2 ∧ finrank ℝ (TangentSpace 𝓜 (fibre t r n)) = 4
  spacelike : ∀ n (u : T n), u ≠ 0 → 0 < induced r n u u
  timeOrientation : ∀ n, metric M r n (future n) (future n) < 0
  transverse : ∀ n, metric M r n (normal M r (-1) n) (normal M r 1 n) < 0
  normals : ∀ n s, s ^ 2 = (1 : ℝ) →
    metric M r n (normal M r s n) (normal M r s n) = 0 ∧
    metric M r n (future n) (normal M r s n) < 0 ∧
    (∀ u : T n, metric M r n (normal M r s n) (mfderiv (𝓡 2) 𝓜 (fibre t r) n u) = 0) ∧
    expansion r n (normal M r s n) < 0

/-- Each interior sphere in the Schwarzschild warped product is compact,
spacelike and future trapped. No angular chart is used at the poles. -/
theorem schwarzschild_trapped_sphere {M r : ℝ} (hr : 0 < r) (hM : r < 2 * M) (t : ℝ) :
    IsTrapped M t r where
  nonempty := sphere_nonempty
  compact := fibre_compact t r
  embedding := fibre_embedding t r
  smooth := fibre_smooth t r
  immersion := fibre_injective_deriv t r
  rank n := ⟨tangent_rank n, ambient_rank _⟩
  spacelike n _ hu := induced_pos hr n hu
  timeOrientation := future_timelike hr hM
  transverse := normals_transverse hr hM
  normals n s hs := ⟨normal_null M r hs n, normal_future hr hM s n,
    normal_orthogonal M t r s n, future_expansion_neg hr hM (normal_future hr hM s n)⟩

end PseudoRiemannian.RoundSphere
