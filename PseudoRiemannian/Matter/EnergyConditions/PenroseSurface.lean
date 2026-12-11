import PseudoRiemannian.Matter.EnergyConditions.PenroseFuture
import PseudoRiemannian.Matter.EnergyConditions.ScreenExpansion
import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalFlow

/-!
# From a trapped surface to conditional null incompleteness

The surface has an embedding, two-dimensional local parametrizations, and
an orthonormal tangent pair at each centre. Both families of null initial
velocities are realized by local normal congruences. Negativity concerns the
trace over the surface, not a free scalar attached to a generator.

The global hypotheses include a timelike product splitting, local existence
and a common C¹ phase-space lift of the geodesics, and generation of the
future boundary by normal segments with regular optics before their endpoints.
In particular we do not deduce the generator statement from global hyperbolicity.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S]

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

/-- Orthonormal-at-centre local parametrizations of a spacelike surface.
Orthonormality is imposed only at the centre of each patch. -/
structure Surface (A : SplitAtlas X ι) (S : Type*) [TopologicalSpace S] where
  embed : S → ℝ × X
  embedding : Topology.IsEmbedding embed
  index : S → ι
  patch : S → OpenPartialHomeomorph S B
  centre : ∀ s, s ∈ (patch s).source
  inside : ∀ s, MapsTo embed (patch s).source (A.coord (index s)).source
  regular : ∀ s, ContDiffOn ℝ 2 (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s).target
  orthonormal : ∀ s,
    let e := fun i : Fin 2 =>
      fderiv ℝ (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s s) (Pi.single i 1)
    ∀ i j, (A.atlas.chart (index s)).inner (A.coord (index s) (embed s)) (e i) (e j) =
      if i = j then 1 else 0

namespace Surface

variable (L : Surface A S)

/-- Coordinates in the ambient chart selected at s. -/
noncomputable def point (s : S) : V := A.coord (L.index s) (L.embed s)

/-- Differential of the local parametrization at y, in the chart selected at s. -/
noncomputable def tangent (s y : S) (i : Fin 2) : V :=
  fderiv ℝ (A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm)
    (L.patch s y) (Pi.single i 1)

theorem point_mem (s : S) : L.point s ∈ (A.atlas.chart (L.index s)).domain := by
  rw [← A.target]
  exact (A.coord (L.index s)).map_source (L.inside s (L.centre s))

/-- The two future null normals are specified along the surface, with
affine, twist-free extensions in the selected local charts. -/
structure Normals (L : Surface A S) where
  field : S → Bool → V → V
  affine : ∀ s b, (A.atlas.chart (L.index s)).IsTwistFreeAffineNullCongruence (field s b)
  future : ∀ s b, (A.coframe (L.index s)).IsFutureDirected (L.point s) (field s b (L.point s))
  transverse : ∀ s b, (A.atlas.chart (L.index s)).inner (L.point s)
    (field s b (L.point s)) (field s (!b) (L.point s)) < 0
  normal : ∀ s b y, y ∈ (L.patch s).source → ∀ i,
    let z := A.coord (L.index s) (L.embed y)
    (A.atlas.chart (L.index s)).inner z (field s b z) (L.tangent s y i) = 0

namespace Normals

variable {L} (D : L.Normals)

/-- The initial vectors for the normal geodesics, indexed by two copies of S. -/
noncomputable def data : NullData A (S × Bool) where
  start a := L.embed a.1
  index a := L.index a.1
  vel a := D.field a.1 a.2 (L.point a.1)
  source a := L.inside a.1 (L.centre a.1)
  nonzero a := (D.affine a.1 a.2).nonvanishing _ (L.point_mem a.1)
  future a := D.future a.1 a.2
  null a := (D.affine a.1 a.2).null _ (L.point_mem a.1)

/-- Trace of the null second fundamental form over the two surface directions. -/
noncomputable def expansion (a : S × Bool) : ℝ :=
  let g := A.atlas.chart (L.index a.1)
  let x := L.point a.1
  let e := L.tangent a.1 a.1
  ∑ i : Fin 2, g.inner x
    (fun ρ => ∑ μ : Fin 4, e i μ * g.covDerivVector (D.field a.1 a.2) μ ρ x) (e i)

/-- The initial optical divergence is fixed by the surface trace. -/
theorem expansion_eq (a : S × Bool) :
    D.expansion a = (A.atlas.chart (L.index a.1)).nullExpansion (D.field a.1 a.2) (L.point a.1) := by
  rcases a with ⟨s,b⟩
  exact ((A.atlas.chart (L.index s)).nullExpansion_eq_screenTrace (L.point_mem s)
    (D.affine s b) (D.field s (!b) (L.point s)) (L.tangent s s)
    ((D.affine s (!b)).null _ (L.point_mem s)) (D.transverse s b).ne
    (D.normal s b s (L.centre s)) (D.normal s (!b) s (L.centre s))
    (L.orthonormal s)).symm

/-- The geometric generator input. Optics are required on strict prefixes only.
At a positive-length generator's start the selected normal field must give the
optics locally. No a priori bound on generator time enters this definition. -/
def GeneratesBoundary : Prop :=
  ∀ q ∈ frontier (A.future (range L.embed)), ∃ a γ t, 0 ≤ t ∧ D.data.Segment a γ t ∧
    γ t = q ∧ (0 < t → ∃ θ : ℝ → ℝ,
      θ =ᶠ[𝓝 0] (A.atlas.chart (L.index a.1)).nullExpansion (D.field a.1 a.2) ∘
        A.coord (L.index a.1) ∘ γ ∧ ∀ r ∈ Ico 0 t, A.RegularOpticsAt γ θ r)

theorem GeneratesBoundary.optical_data {D : L.Normals} (h : D.GeneratesBoundary) :
    ∀ q ∈ frontier (A.future (range L.embed)), ∃ a γ t θ, 0 ≤ t ∧ D.data.Segment a γ t ∧
      γ t = q ∧ θ 0 = D.expansion a ∧ ∀ r ∈ Ico 0 t, A.RegularOpticsAt γ θ r := by
  intro q hq
  obtain ⟨a, γ, t, ht, hseg, he, ho⟩ := h q hq
  rcases ht.eq_or_lt with rfl | hp
  · exact ⟨a, γ, 0, fun _ => D.expansion a, le_rfl, hseg, he, rfl,
      fun _ hr => False.elim ((not_lt_of_ge hr.1) hr.2)⟩
  obtain ⟨θ, hθ, hreg⟩ := ho hp
  refine ⟨a, γ, t, θ, ht, hseg, he, ?_, hreg⟩
  rw [D.expansion_eq, hθ.eq_of_nhds, Function.comp_apply, Function.comp_apply, hseg.1]
  rfl

/-- Apply the flow and compactness arguments without mentioning the coordinate
expressions used to define the initial data. -/
theorem incomplete_from_spray {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [PreconnectedSpace X] [NoncompactSpace X] (ht : A.TimelikeLines) (htime : A.Temporal)
    (hn : A.NullConvergence) (N : NullData A K) (θ₀ : K → ℝ)
    (hc : Continuous θ₀) (hneg : ∀ a, θ₀ a < 0)
    (C : Set (ℝ × X)) (hcompact : IsCompact C) (hne : C.Nonempty)
    (hgen : ∀ q ∈ frontier (A.future C), ∃ a γ t θ, 0 ≤ t ∧ N.Segment a γ t ∧ γ t = q ∧
      θ 0 = θ₀ a ∧ ∀ r ∈ Ico 0 t, A.RegularOpticsAt γ θ r)
    (hlocal : ∀ a, ∃ s > 0, ∃ γ, N.Segment a γ s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (lift : SprayLift N E) :
    ∃ a, (∃ s > 0, ∃ γ, N.Segment a γ s) ∧ ∀ η, ¬N.Segment a η (-2 / θ₀ a) := by
  obtain ⟨F, hflow, heval⟩ := lift.exists_continuous_flow
  exact null_geodesic_incompleteness N (A.future_vertical ht C)
    (A.future_nonempty ht hne) (A.future_proper htime hcompact hne)
    hn θ₀ hc hneg hlocal F hflow heval hgen

/-- Conditional Penrose argument in a timelike splitting. Some null normal
starts a geodesic but no solution for that initial data reaches the focal bound. -/
theorem incomplete_of_trapped [CompactSpace S] [Nonempty S]
    [PreconnectedSpace X] [NoncompactSpace X] (ht : A.TimelikeLines) (htime : A.Temporal)
    (hn : A.NullConvergence) (θ₀ : S × Bool → ℝ) (htrace : θ₀ = D.expansion)
    (hc : Continuous θ₀)
    (htrap : ∀ a, θ₀ a < 0) (hgen : D.GeneratesBoundary)
    (hlocal : ∀ a, ∃ s > 0, ∃ γ, D.data.Segment a γ s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (lift : SprayLift D.data E) :
    ∃ a, (∃ s > 0, ∃ γ, D.data.Segment a γ s) ∧
      ∀ η, ¬D.data.Segment a η (-2 / θ₀ a) := by
  have hne : (range L.embed).Nonempty := range_nonempty L.embed
  have hcompact : IsCompact (range L.embed) := isCompact_range L.embedding.continuous
  refine incomplete_from_spray ht htime hn D.data θ₀ hc htrap
    (range L.embed) hcompact hne ?_ hlocal lift
  rw [htrace]
  exact GeneratesBoundary.optical_data hgen

end Normals
end Surface
end PseudoRiemannian.Penrose
