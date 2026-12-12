import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanCurvature

/-!
# Observer-normalized null expansions

A timelike field fixes a positive scale on each future null normal ray.
It need not have unit length. Testing just the representatives pairing
to −1 with the field is equivalent to testing the whole future cone.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

/-- Check the expansion at the unique scale g(u,W) = −1 on each ray. -/
def NegativeNormalizedExpansions : Prop :=
  ∀ (s : S) (u : TangentSpace Iₘ (embed s)),
    g.form (embed s) u u = 0 →
    g.form (embed s) u (W.field (embed s)) = -1 →
    (∀ w : TangentSpace Iₛ s, g.form (embed s) u (mfderiv Iₛ Iₘ embed s w) = 0) →
    -g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s) u < 0

theorem normalize_future {p : M} {u : TangentSpace Iₘ p}
    (hf : g.form p u (W.field p) < 0) :
    ∃! r : ℝ, 0 < r ∧ g.form p (r • u) (W.field p) = -1 := by
  have hne := hf.ne
  refine ⟨-1 / g.form p u (W.field p), ⟨div_pos_of_neg_of_neg (by norm_num) hf,?_⟩,?_⟩
  · rw [map_smul, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne]
  · rintro r ⟨_,hr⟩
    rw [map_smul, smul_apply, smul_eq_mul] at hr
    exact (eq_div_iff hne).mpr hr

attribute [local irreducible] SpacetimeAtlas.EventSurface.expansionIn
  SpacetimeAtlas.EventSurface.patchAcceleration embeddedMeanCurvature

private theorem trapped_iff_pairing {X : Type*} [TopologicalSpace X] {ι : Type*}
    {A : SpacetimeAtlas X ι} {Y : Type*} [TopologicalSpace Y] (L : A.EventSurface Y) :
    L.Trapped ↔ ∀ s v, L.FutureNormal s v → L.expansionIn s v < 0 := by
  constructor
  · rintro ⟨θ,hθ,h⟩ s v ⟨hn,hf,ho⟩
    rw [← hθ]
    exact h s v hn hf ho
  · exact fun h => ⟨L.expansionIn, rfl, fun s v hn hf ho => h s v ⟨hn,hf,ho⟩⟩

private theorem negative_all (h : g.NegativeNormalizedExpansions hg W embed he hr hpos)
    (s : S) (u : TangentSpace Iₘ (embed s))
    (hu : g.form (embed s) u u = 0) (hf' : g.form (embed s) u (W.field (embed s)) < 0)
    (ho' : ∀ w : TangentSpace Iₛ s, g.form (embed s) u (mfderiv Iₛ Iₘ embed s w) = 0) :
    -g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s) u < 0 := by
  obtain ⟨r,⟨hr,hnorm⟩,_⟩ := g.normalize_future W hf'
  have hnull : g.form (embed s) (r • u) (r • u) = 0 := by
    rw [map_smul, map_smul, smul_apply, hu, smul_zero, smul_zero]
  have horth (w : TangentSpace Iₛ s) :
      g.form (embed s) (r • u) (mfderiv Iₛ Iₘ embed s w) = 0 := by
    rw [map_smul, smul_apply, ho' w, smul_zero]
  have hh := h s (r • u) hnull hnorm horth
  rw [map_smul, smul_eq_mul, ← mul_neg] at hh
  exact neg_of_mul_neg_right hh hr.le

theorem normalizedExpansions_iff_trapped :
    g.NegativeNormalizedExpansions hg W embed he hr hpos ↔
    (g.embeddedSurface hg W embed he hr hpos).toEventSurface.Trapped := by
  rw [trapped_iff_pairing]
  constructor
  · intro h s v hv
    have h' := (g.embeddedSurface_futureNormal_iff hg W embed he hr hpos s v).mp hv
    obtain ⟨hu,hf',ho'⟩ := h'
    exact (g.embeddedSurface_expansion_eq hg W embed he hr hpos s v ho').trans_lt
      (g.negative_all hg W embed he hr hpos h s _ hu hf' ho')
  · intro h s u hn hf ho
    obtain ⟨v,rfl⟩ := (g.embeddedVector hg W embed he hr hpos s).surjective u
    have hN := (g.embeddedSurface_futureNormal_iff hg W embed he hr hpos s v).mpr
      ⟨hn,hf.trans_lt (by norm_num),ho⟩
    exact (g.embeddedSurface_expansion_eq hg W embed he hr hpos s v ho).symm.trans_lt
      (h s v hN)

theorem normalizedExpansions_iff_past :
    g.NegativeNormalizedExpansions hg W embed he hr hpos ↔
      ∀ s, let H := g.embeddedMeanCurvature hg W embed he hr hpos s
           g.form (embed s) H H < 0 ∧ 0 < g.form (embed s) H (W.field (embed s)) :=
  (g.normalizedExpansions_iff_trapped hg W embed he hr hpos).trans
    (g.embeddedSurface_trapped_iff hg W embed he hr hpos)

end PseudoRiemannian.Penrose.C4Metric
