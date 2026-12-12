import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausal
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrientation

/-! # Lifting a chartwise null segment to the event space -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

theorem nullArc_of_chart_null (ho : A.ConsistentTimeOrientation)
    {i : ι} {c : ℝ → V} {a b : ℝ}
    (hm : MapsTo c (Icc a b) (A.atlas.chart i).domain)
    (hr : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 c t)
    (hg : ∀ t ∈ Icc a b, (A.atlas.chart i).IsGeodesicAt c t)
    (hn : ∀ t ∈ Icc a b, (A.atlas.chart i).IsNull (c t) (deriv c t))
    (hf : ∀ t ∈ Icc a b, (A.coframe i).IsFutureDirected (c t) (deriv c t)) :
    A.NullArc ((A.coord i).symm ∘ c) a b := by
  let γ := (A.coord i).symm ∘ c
  intro t ht
  have hx : c t ∈ (A.coord i).target := by rw [A.target]; exact hm ht
  have hγ : ContinuousAt γ t :=
    ((A.coord i).continuousOn_symm.continuousAt
      ((A.coord i).open_target.mem_nhds hx)).comp (hr t ht).continuousAt
  have hi : γ t ∈ (A.coord i).source := (A.coord i).map_target hx
  have he : A.coord i ∘ γ =ᶠ[𝓝 t] c := by
    filter_upwards [(hr t ht).continuousAt ((A.coord i).open_target.mem_nhds hx)] with s hs
    exact (A.coord i).right_inv hs
  have hp : A.coord i (γ t) = c t := he.eq_of_nhds
  have hv : deriv c t ≠ 0 := by
    intro hz
    have h := hf t ht
    simp [OrthonormalCoframe.IsFutureDirected, hz] at h
  refine ⟨hγ,?_⟩
  intro j hj d
  let e := A.atlas.transition i j
  have ho' : c t ∈ e.overlap := hp ▸ A.overlap i j (γ t) hi hj
  have hd : d =ᶠ[𝓝 t] e.toFun ∘ c := by
    filter_upwards [hγ ((A.coord i).open_source.mem_nhds hi),
      hγ ((A.coord j).open_source.mem_nhds hj), he] with s hsi hsj hs
    exact (A.change i j (γ s) hsi hsj).symm.trans (congrArg e.toFun hs)
  obtain ⟨hd₂,hdn,hdv⟩ := e.null_tangent (hr t ht) ho' hd (hn t ht) hv
  refine ⟨hd₂,e.geodesicAt (fun μ ν => (A.atlas.smooth_chart j μ ν).of_le (by norm_num))
    (hr t ht) ho' hd (hg t ht),hdn,?_⟩
  have hc : ContDiffAt ℝ 1 (A.coord i ∘ γ) t :=
    ((hr t ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).congr_of_eventuallyEq he
  have hvel : deriv d t = A.tangentChange i j (γ t) (deriv c t) := by
    rw [← he.deriv_eq]
    exact (A.change_velocity hγ hi hj hc).2
  obtain ⟨htime,hfuture⟩ := A.localTimelike_future i (A.coord_mem_domain hi)
  obtain ⟨htime',hfuture'⟩ := A.tangentChange_future ho hi hj htime hfuture
  apply (SplitAtlas.null_future_iff_inner_neg _ (A.coord_mem_domain hj) hdn hdv
    htime' hfuture').mpr
  change (A.atlas.chart j).inner (A.coord j (γ t)) (deriv d t) _ < 0
  rw [hvel,A.tangentChange_inner hi hj]
  rw [hp] at htime hfuture ⊢
  exact (SplitAtlas.null_future_iff_inner_neg _ (hm ht) (hn t ht) hv htime hfuture).mp (hf t ht)

theorem reaches_of_chart_null (ho : A.ConsistentTimeOrientation)
    {i : ι} {c : ℝ → V} {a b : ℝ} (hab : a < b)
    (hm : MapsTo c (Icc a b) (A.atlas.chart i).domain)
    (hr : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 c t)
    (hg : ∀ t ∈ Icc a b, (A.atlas.chart i).IsGeodesicAt c t)
    (hn : ∀ t ∈ Icc a b, (A.atlas.chart i).IsNull (c t) (deriv c t))
    (hf : ∀ t ∈ Icc a b, (A.coframe i).IsFutureDirected (c t) (deriv c t)) :
    A.Reaches ((A.coord i).symm (c a)) ((A.coord i).symm (c b)) :=
  Relation.ReflTransGen.single (.inr ⟨(A.coord i).symm ∘ c,a,b,hab,rfl,rfl,
    A.nullArc_of_chart_null ho hm hr hg hn hf⟩)

end PseudoRiemannian.Penrose.SpacetimeAtlas
