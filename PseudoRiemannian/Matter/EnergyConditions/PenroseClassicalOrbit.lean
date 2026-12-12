import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalFlow

/-!
# Endpoint limits of complete timelike flows

If an orbit converges at either end, every time translation fixes the
limit. Its orbit has zero velocity, contradicting strict timelikeness.
There is no need to exclude periodic or other closed causal curves.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Filter Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*}
  (A : SpacetimeAtlas M ι) (φ : Flow ℝ M)
  (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)

include hφ

private theorem orbit_no_endpoint {l : Filter ℝ} [NeBot l]
    (hs : ∀ s : ℝ, Tendsto (fun t : ℝ => t + s) l l)
    (p x : M) : ¬ Tendsto (fun t => φ t p) l (𝓝 x) := by
  intro h
  have fixed (s : ℝ) : φ s x = x := by
    have hshift : Tendsto (fun t => φ (t + s) p) l (𝓝 x) := h.comp (hs s)
    have hflow : Tendsto (fun t => φ s (φ t p)) l (𝓝 (φ s x)) :=
      (φ.continuous continuous_const continuous_id).continuousAt.tendsto.comp h
    exact tendsto_nhds_unique
      (hflow.congr' (Eventually.of_forall fun t => by rw [← φ.map_add, add_comm])) hshift
  obtain ⟨i, hi⟩ := A.cover (φ 0 x)
  have hp := ((hφ x 0).2 i hi).2.2
  have he : (A.coord i ∘ fun t => φ t x) = fun _ : ℝ => A.coord i x :=
    funext fun t => congrArg _ (fixed t)
  unfold OrthonormalCoframe.IsFutureDirected at hp
  simp [he] at hp

theorem orbit_endless_unconditional (p : M) :
    (∀ x, ¬ Tendsto (fun t => φ t p) atBot (𝓝 x)) ∧
    (∀ x, ¬ Tendsto (fun t => φ t p) atTop (𝓝 x)) :=
  ⟨A.orbit_no_endpoint φ hφ (fun s => tendsto_atBot_add_const_right _ s tendsto_id) p,
   A.orbit_no_endpoint φ hφ (fun s => tendsto_atTop_add_const_right _ s tendsto_id) p⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
