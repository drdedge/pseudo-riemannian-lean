import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTheorem

/-!
# A single coordinate tube on each competing normal segment

Only the coordinate representatives are specified. Their metric equality
follows from the isometry law on the actual chart overlap.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology FermiJet
open scoped ContDiff Matrix Manifold

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {X : Type*} [TopologicalSpace X] {S : Type*} [TopologicalSpace S]

namespace SpacetimeAtlas

variable (A : SpacetimeAtlas M ι)

/-- One ordinary chart, a parallel-frame jet and one atlas chart realizing
its quadratic coordinate formula near the compact axis. -/
def HasTube (γ : ℝ → M) (T : ℝ) : Prop :=
  ∃ (i j : ι) (F : FermiJet (A.atlas.chart i)) (P : F.Tube T),
    (∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source ∧ A.coord i (γ t) = F.c t) ∧
    ∀ y ∈ P.e.source, ∃ p ∈ (A.coord i).source, p ∈ (A.coord j).source ∧
      A.coord i p = F.tube y ∧ A.coord j p = y

variable {A} {γ : ℝ → M} {T : ℝ}

private theorem tube_metric {i j : ι} {F : FermiJet (A.atlas.chart i)} (P : F.Tube T)
    (hr : ∀ y ∈ P.e.source, ∃ p ∈ (A.coord i).source, p ∈ (A.coord j).source ∧
      A.coord i p = F.tube y ∧ A.coord j p = y) :
    ∀ y ∈ P.e.source, (A.atlas.chart j).val y = P.metric.val y := by
  let τ := A.atlas.transition j i
  have he (y) (hy : y ∈ P.e.source) : y ∈ τ.overlap ∧ τ.toFun y = F.tube y := by
    obtain ⟨p,hi,hj,hp,hq⟩ := hr y hy
    rw [← hq] at hp ⊢
    exact ⟨A.overlap j i p hj hi, (A.change j i p hj hi).trans hp⟩
  intro y hy
  have hj : jacobian τ.toFun y = jacobian F.tube y := by
    ext a b
    have h : (fun z => τ.toFun z a) =ᶠ[𝓝 y] (fun z => F.tube z a) := by
      filter_upwards [P.e.open_source.mem_nhds hy] with z hz
      exact congrFun (he z hz).2 a
    unfold jacobian partialDeriv
    rw [h.fderiv_eq]
  rw [τ.isometry y (he y hy).1, hj, (he y hy).2]
  rfl

theorem HasTube.adapted {e : (ℝ × X) ≃ₜ M} {δ : ℝ → ℝ × X}
    (htube : A.HasTube (e ∘ δ) T) (hT : 0 < T)
    (h : (A.pullback e).NullArc δ 0 T) : (A.pullback e).Adapted δ T := by
  obtain ⟨i,j,F,P,hi,hr⟩ := htube
  have hj := tube_metric P hr
  let B := A.pullback e
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 T) :
      δ t ∈ (B.coord j).source ∧ B.coord j (δ t) = axis t := by
    obtain ⟨p,hp,hq,hu,hv⟩ := hr _ (P.visit t ht)
    have he : p = e (δ t) := (A.coord i).injOn hp (hi t ht).1
      (hu.trans ((F.tube_axis t).trans (hi t ht).2.symm))
    subst p
    exact ⟨hq,hv⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hd := ((h 0 h0).2 j (hcoord 0 h0).1).1.differentiableAt (by norm_num)
  have hv : deriv (B.coord j ∘ δ) 0 = (Pi.single 0 1 : V) :=
    (uniqueDiffOn_Icc hT 0 h0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
      ((axis_hasDerivAt 0).hasDerivWithinAt.congr (fun t ht => (hcoord _ ht).2)
        (hcoord 0 h0).2)
  have hline (t : ℝ) : B.coord j (δ 0) + t • deriv (B.coord j ∘ δ) 0 = axis t := by
    rw [(hcoord 0 h0).2, hv]
    ext k
    simp [axis, Pi.single_apply, mul_ite]
  refine ⟨j,fun t ht => (hcoord t ht).1,fun t ht => (hcoord t ht).2.trans (hline t).symm,?_⟩
  intro t ht
  have hm : ∀ᶠ u in 𝓝 t, axis u ∈ P.e.source :=
    continuous_axis.continuousAt (P.e.open_source.mem_nhds (P.visit _ ht))
  filter_upwards [P.flat (B.atlas.smooth_chart i) ht, hm] with u hu hmem
  rw [hline, (hcoord 0 h0).2]
  refine ⟨(hj _ hmem).trans (hu.1.trans (hj _ (P.visit 0 h0)).symm),fun a b d => ?_⟩
  exact (MetricField.christoffel_eq_of_eqOn P.e.open_source hmem hj a b d).trans
    (hu.2 a b d)

theorem RegularArcCharts.hasTube (hr : A.RegularArcCharts)
    (hT : 0 < T) (h : A.NullArc γ 0 T)
    (ha : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, ¬ A.Before (γ u) (γ v))
    (hinj : InjOn γ (Icc 0 T)) : A.HasTube γ T := by
  obtain ⟨i,hr',hg,hi⟩ := hr γ T hT h ha
  have hh (t) (ht : t ∈ Icc 0 T) := (h t ht).2 i (hi t ht)
  have hgeo : (A.atlas.chart i).IsGeodesic (A.coord i ∘ γ) (Icc 0 T) := by
    intro t ht
    refine ⟨?_,(hh t ht).2.1⟩
    rw [← A.target]
    exact (A.coord i).map_source (hi t ht)
  obtain ⟨F,hc,hs⟩ := FermiJet.exists_of_geodesic hg hT (fun t ht => (hh t ht).1)
    hgeo (hh 0 ⟨le_rfl,hT.le⟩).2.2.2.ne_zero
  have hj : InjOn F.c (Icc 0 T) := by
    intro s hs' t ht he
    rw [hc hs',hc ht] at he
    exact hinj hs' ht ((A.coord i).injOn (hi _ hs') (hi _ ht) he)
  obtain ⟨P⟩ := F.exists_tube hs hj

  obtain ⟨j,_,hj'⟩ := hr' P.e P.metric P.transition P.formula.symm rfl rfl P.smoothInv
  refine ⟨i,j,F,P,fun t ht => ⟨hi t ht,(hc ht).symm⟩,?_⟩
  intro y hy
  have hy' : F.tube y ∈ (A.coord i).target := by
    rw [A.target]
    exact P.maps hy
  have hp := (A.coord i).map_target hy'
  have he := (A.coord i).right_inv hy'
  obtain ⟨hq,hj⟩ := hj' _ hp (by rw [he, ← P.formula]; exact P.e.map_source hy)
  exact ⟨_,hp,hq,he,by rw [hj,he,← P.formula,P.e.left_inv hy]⟩

end SpacetimeAtlas
end PseudoRiemannian.Penrose
