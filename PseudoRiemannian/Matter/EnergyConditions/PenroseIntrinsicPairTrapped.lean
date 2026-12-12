import PseudoRiemannian.Matter.EnergyConditions.PenroseNextSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenBoundary

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S)

/-- A patch as a variation in the original spacetime coordinates. -/
noncomputable def patchVariation (s : S) : Variation 2 4 where
  ambient := A.atlas.chart (L.index s)
  domain := (L.patch s).target
  isOpen_domain := (L.patch s).open_target
  point := A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm
  maps := by
    intro y hy
    rw [← A.target]
    exact (A.coord _).map_source (L.inside s ((L.patch s).map_target hy))

noncomputable def patchAcceleration (s : S) (i : Fin 2) : V :=
  let F := L.patchVariation s
  fun ρ => F.along (fun y ν => F.tangent i ν y) i ρ (L.patch s s)

/-- The expansion in a direction is the negative trace of the boundary form.
The chosen parameters are orthonormal at the centre. -/
noncomputable def expansionIn (s : S) (v : V) : ℝ :=
  -(∑ i, (A.atlas.chart (L.index s)).inner (L.point s) (L.patchAcceleration s i) v)

/-- A sign condition on the future null normal cone at each centre. -/
def NegativeOnNormals (θ : S → V → ℝ) : Prop :=
  ∀ s v, (A.atlas.chart (L.index s)).IsNull (A.coord (L.index s) (L.embed s)) v →
    (A.coframe (L.index s)).IsFutureDirected (L.point s) v →
    (∀ i, (A.atlas.chart (L.index s)).inner (A.coord (L.index s) (L.embed s))
      v (L.tangent s s i) = 0) →
    θ s v < 0

/-- Both future null directions have strictly negative expansion at every point. -/
def Trapped : Prop :=
  ∃ θ : S → V → ℝ, θ = L.expansionIn ∧ L.NegativeOnNormals θ

variable {X : Type*} [TopologicalSpace X] (e : (ℝ × X) ≃ₜ M)

theorem pull_acceleration (s : S) (i : Fin 2) :
    (L.pull e).patchAcceleration s i = L.patchAcceleration s i := by
  have he : ((L.pull e).parametrization s).point = (L.patchVariation s).point := by
    funext u
    exact congrArg (A.coord (L.index s)) (e.apply_symm_apply (L.embed ((L.patch s).symm u)))
  simp only [Surface.patchAcceleration, patchAcceleration, Variation.along, Variation.tangent, he]
  rfl

variable {L}

theorem NormalGerms.expansion_eq (e : (ℝ × X) ≃ₜ M) (N : L.NormalGerms) (a : S × Bool) :
    N.expansion a = L.expansionIn a.1 (N.field a.1 a.2 a.1) := by
  have h := (N.pull e).boundary_trace a
  have hp : (L.pull e).point a.1 = L.point a.1 :=
    congrArg (A.coord (L.index a.1)) (e.apply_symm_apply _)
  simp only [L.pull_acceleration e, hp, N.pull_expansion e] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

theorem NegativeOnNormals.apply_germ {θ : S → V → ℝ} (h : L.NegativeOnNormals θ)
    (N : L.NormalGerms) (f : S × Bool → ℝ)
    (he : ∀ a : S × Bool, f a = θ a.1 (N.field a.1 a.2 a.1)) : ∀ a, f a < 0 := by
  intro a
  apply (he a).trans_lt
  exact h a.1 _ (N.null a.1 a.2 a.1 (L.centre a.1)) (N.future a.1 a.2)
    (N.normal a.1 a.2 a.1 (L.centre a.1))

theorem Trapped.expansion_neg (h : L.Trapped) (e : (ℝ × X) ≃ₜ M)
    (N : L.NormalGerms) (f : S × Bool → ℝ) (hf : f = N.expansion) : ∀ a, f a < 0 := by
  obtain ⟨θ,hθ,hn⟩ := h
  apply NegativeOnNormals.apply_germ hn N f
  intro a
  exact (congrFun hf a).trans ((N.expansion_eq e a).trans
    (congrFun (congrFun hθ.symm a.1) (N.field a.1 a.2 a.1)))

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
