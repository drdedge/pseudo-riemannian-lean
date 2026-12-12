import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalComparison

/-!
# Reduction of closed causality to timelike sequences

Timelike crossing precludes an endpoint obstruction that can be propagated
indefinitely in both time directions. No compact global enclosure or
limit-curve principle is an input to the argument.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

theorem reaches_in_closure_before (ho : A.ConsistentTimeOrientation)
    (ht : A.ContinuousTimeCoframe) {p q : M} (h : A.Reaches p q) :
    (p,q) ∈ closure {z : M × M | A.Before z.1 z.2} := by
  apply mem_closure_iff_nhds.mpr
  intro N hN
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨r,hr,hrp⟩ := mem_closure_iff_nhds.mp (A.mem_closure_chronological_past ho ht p) S hS
  exact ⟨(r,q),hST ⟨hr,mem_of_mem_nhds hT⟩,A.push_right ho ht hrp h⟩

variable [T2Space M] (φ : Flow ℝ M)
  (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
  {C : Set M} (hC : A.TimelikeCauchy C)

include hφ hC

theorem crossing_before_sample (u : ℕ → M) (hu : ∀ n, A.Before (u n) (u (n+1)))
    (he : ∀ z, ¬ Tendsto u atTop (𝓝 z)) :
    ∃ c ∈ C, ∃ n, A.Before c (u n) := by
  let l (n : ℕ) := φ (n * (-1 : ℝ)) (u 0)
  obtain ⟨x,hx,xl,xr⟩ := A.join_samples (a := l) (b := u)
    (by simp [l,φ.map_zero_apply])
    (fun n => A.before_flow φ hφ (u 0) _ _ (by push_cast; linarith)) hu
  obtain ⟨c,hc,_,n,hn⟩ := A.cross_samples hC x hx
    (by simp only [xl]; exact A.sampled_no_limit φ hφ hC (by norm_num : (-1 : ℝ) ≠ 0) (u 0))
    (by simp only [xr]; exact he)
  exact ⟨c,hc,n,by rwa [xr] at hn⟩

theorem crossing_after_sample (v : ℕ → M) (hv : ∀ n, A.Before (v (n+1)) (v n))
    (he : ∀ z, ¬ Tendsto v atTop (𝓝 z)) :
    ∃ d ∈ C, ∃ m, A.Before (v m) d := by
  let r (n : ℕ) := φ (n * (1 : ℝ)) (v 0)
  obtain ⟨y,hy,yl,yr⟩ := A.join_samples (a := v) (b := r)
    (by simp [r,φ.map_zero_apply]) hv
    (fun n => A.before_flow φ hφ (v 0) _ _ (by push_cast; linarith))
  obtain ⟨d,hd,⟨m,hm⟩,_⟩ := A.cross_samples hC y hy
    (by simp only [yl]; exact he)
    (by simp only [yr]; exact A.sampled_no_limit φ hφ hC one_ne_zero (v 0))
  exact ⟨d,hd,m,by rwa [yl] at hm⟩

omit [T2Space M] hφ hC in
/-- A strict chronological step on each side of a limit of timelike
pairs is enough to give chronology between the outer events. -/
theorem before_of_sandwich (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    {c p q d : M} (hl : A.Before c p) (hr : A.Before q d)
    (h : (p,q) ∈ closure {z : M × M | A.Before z.1 z.2}) : A.Before c d := by
  obtain ⟨⟨a,b⟩,⟨hca,hbd⟩,hab⟩ := mem_closure_iff.mp h _
    ((A.future_open ho ht c).prod (A.isOpen_past ho ht d)) ⟨hl,hr⟩
  exact Relation.TransGen.trans (Relation.TransGen.trans hca hab) hbd

end PseudoRiemannian.Penrose.SpacetimeAtlas
