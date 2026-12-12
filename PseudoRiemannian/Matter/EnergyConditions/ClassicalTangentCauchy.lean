import PseudoRiemannian.Matter.EnergyConditions.ClassicalSpacetime
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCauchy

/-! # The Cauchy condition for an intrinsic time-oriented metric -/

namespace PseudoRiemannian.Penrose.C4Metric

open Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)

/-- The velocity of a C¹ germ is timelike and pairs negatively with the observer. -/
def FutureTimelikeAt (γ : ℝ → M) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t ∧
    let v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
    g.form (γ t) v v < 0 ∧ g.form (γ t) v (W.field (γ t)) < 0

/-- A closed piece has timelike germs up to both endpoints. A positive affine
change of parameter permits joining pieces of different lengths. -/
def TimelikePieceOn (f : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ∃ (γ : ℝ → M) (m d : ℝ), 0 < m ∧
    (∀ t ∈ Icc a b, g.FutureTimelikeAt W γ (m * t + d)) ∧
    EqOn f (fun t => γ (m * t + d)) (Icc a b)

/-- A continuous curve with a finite timelike subdivision on each unit interval. -/
def PiecewiseTimelike (f : ℝ → M) : Prop :=
  Continuous f ∧ ∀ n : ℤ,
    Relation.ReflTransGen (g.TimelikePieceOn W f) (n : ℝ) ((n : ℝ) + 1)

/-- Every piecewise C¹ future timelike curve without a past or future endpoint
meets the set at exactly one parameter. -/
def TimelikeCauchy (C : Set M) : Prop :=
  ∀ f : ℝ → M, g.PiecewiseTimelike W f →
    (∀ x : M, ¬ Tendsto f atBot (𝓝 x)) → (∀ x : M, ¬ Tendsto f atTop (𝓝 x)) →
    ∃! t, f t ∈ C

omit [IsManifold I ∞ M] in
private theorem lift_velocity {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    (hs : γ t ∈ e.source) :
    coordinateLift e (e (γ t)) (deriv (e ∘ γ) t) = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  have hd := (contMDiffAt_of_mem_maximalAtlas he hs).mdifferentiableAt (by simp)
  have hv : deriv (e ∘ γ) t = mfderiv 𝓘(ℝ, ℝ) I (e ∘ γ) t (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hv, mfderiv_comp t hd (hγ.mdifferentiableAt (by simp))]
  exact coordinateLift_chart_mfderiv e he hs _

/-- The metric and orientation tests on the tangent bundle give the same
future timelike germs as the chartwise tests. -/
theorem futureTimelikeAt_iff (γ : ℝ → M) (t : ℝ) :
    g.FutureTimelikeAt W γ t ↔ (g.canonicalSpacetimeAtlas hg W).FutureTimelikeAt γ t := by
  let A := g.canonicalSpacetimeAtlas hg W
  have cones (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) (i : M) (hi : γ t ∈ (chartAt V i).source) :
      let p := chartAt V i (γ t)
      let v := deriv (chartAt V i ∘ γ) t
      let u := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
      (A.atlas.chart i).IsTimelike p v ∧ (A.coframe i).IsFutureDirected p v ↔
        g.form (γ t) u u < 0 ∧ g.form (γ t) u (W.field (γ t)) < 0 := by
    intro p v u
    let e := chartAt V i
    have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hv : coordinateLift e (e (γ t)) v = u := lift_velocity hγ e he hi
    refine and_congr ?_ ((g.toSpacetimeAtlas_future_iff (chartAt V)
      (fun j => IsManifold.chart_mem_maximalAtlas j) (fun j => ⟨j, mem_chart_source V j⟩)
      hg W i (e.map_source hi) v).trans ?_)
    · change (g.chart e he).inner (e (γ t)) v v < 0 ↔ _
      erw [g.chart_inner, hv, e.left_inv hi]
    · change g.form (e.symm (e (γ t))) (coordinateLift e (e (γ t)) v)
        (W.field (e.symm (e (γ t)))) < 0 ↔ _
      erw [hv, e.left_inv hi]
  constructor
  · rintro ⟨hγ, hu⟩
    refine ⟨hγ.continuousAt, fun i hi => ⟨?_, (cones hγ i hi).mpr hu⟩⟩
    have he : chartAt V i ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas i
    have hc : ContMDiffAt I I 1 (chartAt V i) (γ t) :=
      (contMDiffAt_of_mem_maximalAtlas he hi).of_le (by simp)
    exact (hc.comp t hγ).contDiffAt
  · intro h
    obtain ⟨hc, hv⟩ := h.2 (γ t) (mem_chart_source V _)
    have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
      contMDiffAt_iff_target.mpr ⟨h.1, hc.contMDiffAt⟩
    exact ⟨hγ, (cones hγ _ (mem_chart_source V _)).mp hv⟩

theorem piecewiseTimelike_iff (f : ℝ → M) :
    g.PiecewiseTimelike W f ↔ (g.canonicalSpacetimeAtlas hg W).PiecewiseTimelike f := by
  have hp : g.TimelikePieceOn W f = (g.canonicalSpacetimeAtlas hg W).TimelikePieceOn f := by
    funext a b
    apply propext
    simp only [TimelikePieceOn, SpacetimeAtlas.TimelikePieceOn, g.futureTimelikeAt_iff hg W]
  rw [PiecewiseTimelike, SpacetimeAtlas.PiecewiseTimelike, hp]

theorem timelikeCauchy_iff (C : Set M) :
    g.TimelikeCauchy W C ↔ (g.canonicalSpacetimeAtlas hg W).TimelikeCauchy C := by
  simp only [TimelikeCauchy, SpacetimeAtlas.TimelikeCauchy, g.piecewiseTimelike_iff hg W]

end PseudoRiemannian.Penrose.C4Metric
