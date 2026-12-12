import PseudoRiemannian.Matter.EnergyConditions.ClassicalCausalConvex

/-! # Compact causal diamonds between compact sets -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  [T2Space M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  (hs : A.SmoothCover) (hm : A.MetricCover) (ho : A.ConsistentTimeOrientation)
  (ht : A.ContinuousTimeCoframe) {C : Set M} (hC : A.TimelikeCauchy C)

include hs hm ho ht hC

theorem compact_diamond_sets {P Q : Set M} (hP : IsCompact P) (hQ : IsCompact Q) :
    IsCompact {z | ∃ p ∈ P, ∃ q ∈ Q, A.CurveReaches p z ∧ A.CurveReaches z q} := by
  choose u v hw using fun x => A.exists_chronologicalDiamond_of_timelikeCauchy ho ht hs hm hC
    x univ univ_mem
  let R (w : M × M) := {x | A.Before (u w.1) x} ×ˢ {y | A.Before y (v w.2)}
  have hR (w) : IsOpen (R w) :=
    (A.future_open ho ht _).prod (A.isOpen_past ho ht _)
  obtain ⟨J,hJ⟩ := (hP.prod hQ).elim_finite_subcover R hR
    (fun w _ => mem_iUnion.mpr ⟨w,(hw w.1).1.1,(hw w.2).1.2⟩)
  let K := ⋃ w ∈ J, {z | A.CurveReaches (u w.1) z ∧ A.CurveReaches z (v w.2)}
  have hK : IsCompact K := J.isCompact_biUnion fun _ _ =>
    A.curve_diamonds_of_timelikeCauchy hs hm ho ht hC _ _
  let B := {w : (M × M) × M | A.CurveReaches w.1.1 w.2 ∧ A.CurveReaches w.2 w.1.2}
  have hG := A.closed_curve_graph_of_timelikeCauchy hs hm ho ht hC
  have hB : IsClosed B :=
    (hG.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hG.preimage (continuous_snd.prodMk continuous_fst.snd))
  have he : {z | ∃ p ∈ P, ∃ q ∈ Q, A.CurveReaches p z ∧ A.CurveReaches z q} =
      Prod.snd '' (((P ×ˢ Q) ×ˢ K) ∩ B) := by
    ext z
    constructor
    · rintro ⟨p,hp,q,hq,hpz,hzq⟩
      obtain ⟨w,hw',h⟩ := mem_iUnion₂.mp (hJ (show (p,q) ∈ P ×ˢ Q from ⟨hp,hq⟩))
      refine ⟨((p,q),z),⟨⟨⟨hp,hq⟩,?_⟩,hpz,hzq⟩,rfl⟩
      exact mem_iUnion₂.mpr ⟨w,hw',
        A.curveReaches_of_reaches (A.reaches_before (A.push_right_curveReaches ho ht h.1 hpz)),
        A.curveReaches_of_reaches (A.reaches_before (A.push_left_curveReaches ho ht hzq h.2))⟩
    · rintro ⟨⟨⟨p,q⟩,z⟩,⟨⟨⟨hp,hq⟩,_⟩,h⟩,rfl⟩
      exact ⟨p,hp,q,hq,h⟩
  rw [he]
  exact (((hP.prod hQ).prod hK).inter_right hB).image continuous_snd

end PseudoRiemannian.Penrose.SpacetimeAtlas
