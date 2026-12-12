import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetTube
import PseudoRiemannian.Matter.EnergyConditions.PenroseAdapted
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrder

/-! # Adaptation by closure under ordinary smooth coordinate changes -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable section

namespace SplitAtlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

/-- Ordinary C³ reparametrizations of a chart occur in the atlas. The
condition concerns all smooth coordinate changes, independently of curves
or the vanishing of any connection coefficients. -/
def Reparametrizes (i : ι) : Prop :=
  ∀ (e : OpenPartialHomeomorph V V) (h : MetricField 4) (τ : ChartTransition h (A.atlas.chart i)),
    τ.toFun = ⇑e → τ.overlap = e.source → h.domain = e.source →
    ContDiffOn ℝ 3 e.symm e.target →
    ∃ j, (∀ y ∈ e.source, (A.atlas.chart j).val y = h.val y) ∧
      ∀ p ∈ (A.coord i).source, A.coord i p ∈ e.target →
      p ∈ (A.coord j).source ∧ A.coord j p = e.symm (A.coord i p)

open FermiJet

variable {A} {γ : ℝ → ℝ × X} {T : ℝ} {i : ι}

theorem adapted_of_tube (ha : A.Reparametrizes i) (hT : 0 < T)
    (h : A.NullArc γ 0 T) (hi : ∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source)
    {F : FermiJet (A.atlas.chart i)} (P : F.Tube T)
    (hc : ∀ t ∈ Icc 0 T, A.coord i (γ t) = F.c t) : A.Adapted γ T := by
  obtain ⟨j,hj,he⟩ := ha P.e P.metric P.transition P.formula.symm rfl rfl P.smoothInv
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 T) :
      γ t ∈ (A.coord j).source ∧ A.coord j (γ t) = axis t := by
    have hmem : A.coord i (γ t) ∈ P.e.target := by
      rw [hc t ht, ← F.tube_axis, ← P.formula]
      exact P.e.map_source (P.visit _ ht)
    obtain ⟨hm,heq⟩ := he (γ t) (hi _ ht) hmem
    exact ⟨hm, heq.trans ((congrArg P.e.symm (hc _ ht)).trans (P.straight _ ht))⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hd := ((h 0 h0).2 j (hcoord 0 h0).1).1.differentiableAt (by norm_num)
  have hv : deriv (A.coord j ∘ γ) 0 = (Pi.single 0 1 : V) :=
    (uniqueDiffOn_Icc hT 0 h0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
      ((axis_hasDerivAt 0).hasDerivWithinAt.congr (fun t ht => (hcoord _ ht).2)
        (hcoord 0 h0).2)
  have hline (t : ℝ) : A.coord j (γ 0) + t • deriv (A.coord j ∘ γ) 0 = axis t := by
    rw [(hcoord 0 h0).2, hv]
    ext k
    simp [axis, Pi.single_apply, mul_ite]
  refine ⟨j,fun t ht => (hcoord t ht).1,fun t ht => (hcoord t ht).2.trans (hline t).symm,?_⟩
  intro t ht
  have hm : ∀ᶠ u in 𝓝 t, axis u ∈ P.e.source :=
    continuous_axis.continuousAt (P.e.open_source.mem_nhds (P.visit _ ht))
  filter_upwards [P.flat (A.atlas.smooth_chart i) ht, hm] with u hu hmem
  rw [hline, (hcoord 0 h0).2, hj _ hmem, hj _ (P.visit 0 h0)]
  refine ⟨hu.1,fun a b d => ?_⟩
  exact (MetricField.christoffel_eq_of_eqOn P.e.open_source hmem hj a b d).trans
    (hu.2 a b d)

end SplitAtlas
end
end PseudoRiemannian.Penrose
