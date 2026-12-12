import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJet
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeSmooth
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeAxis

/-! # One nonsingular coordinate tube for a compact embedded geodesic segment -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable section

namespace FermiJet

variable {g : MetricField 4} (F : FermiJet g)

theorem continuous_axis : Continuous axis :=
  continuous_iff_continuousAt.mpr fun t => (axis_hasDerivAt t).continuousAt

theorem tube_neighbourhood {K : Set ℝ} (hk : IsCompact K) (hs : K ⊆ F.I)
    (hi : InjOn F.c K) :
    ∃ e : OpenPartialHomeomorph V V, ⇑e = F.tube ∧ axis '' K ⊆ e.source ∧
      e.source ⊆ F.strip ∧ MapsTo F.tube e.source g.domain ∧
      (∀ x ∈ e.source, (jacobian F.tube x).det ≠ 0) ∧
      ContDiffOn ℝ 3 e.symm e.target := by
  let U := F.strip ∩ F.tube ⁻¹' g.domain
  have ho : IsOpen U :=
    F.regular_tube.continuousOn.isOpen_inter_preimage F.open_strip g.isOpen_domain
  have hsub : axis '' K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨F.axis_mem (hs ht), show F.tube (axis t) ∈ g.domain by
      rw [tube_axis]
      exact F.inside (hs ht)⟩
  have hdet : ∀ x ∈ axis '' K, (jacobian F.tube x).det ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [F.jacobian_axis (hs ht)]
    exact F.basis _ (hs ht)
  have hu : U ⊆ F.strip := inter_subset_left
  obtain ⟨W,hw,hkw,hwu,hj⟩ :=
    exists_nonsingular_neighbourhood ho hsub (F.regular_tube.mono hu) hdet
  have hin : InjOn F.tube (axis '' K) := by
    rintro _ ⟨s,hs',rfl⟩ _ ⟨t,ht',rfl⟩ he
    rw [tube_axis, tube_axis] at he
    exact congrArg axis (hi hs' ht' he)
  obtain ⟨e,hke,hew,he,hc⟩ := exists_smooth_tube hw hkw (hk.image continuous_axis)
    hin (F.regular_tube.mono (hwu.trans hu)) hj
  exact ⟨e,he,hke,hew.trans (hwu.trans hu),fun _ hx => (hwu (hew hx)).2,
    fun x hx => hj x (hew hx),hc⟩

/-- A single chart through a whole interval, oriented from new coordinates to old. -/
structure Tube (T : ℝ) where
  e : OpenPartialHomeomorph V V
  visit : ∀ t ∈ Icc (0 : ℝ) T, axis t ∈ e.source
  formula : ⇑e = F.tube
  inStrip : e.source ⊆ F.strip
  maps : MapsTo F.tube e.source g.domain
  det : ∀ x ∈ e.source, (jacobian F.tube x).det ≠ 0
  smoothInv : ContDiffOn ℝ 3 e.symm e.target

variable {T : ℝ}

theorem exists_tube (hs : Icc 0 T ⊆ F.I) (hi : InjOn F.c (Icc 0 T)) :
    Nonempty (F.Tube T) := by
  obtain ⟨e,he,hk,hs',hm,hj,hc⟩ := F.tube_neighbourhood isCompact_Icc hs hi
  exact ⟨⟨e,fun t ht => hk (mem_image_of_mem _ ht),he,hs',hm,hj,hc⟩⟩

namespace Tube

variable {F : FermiJet g} (P : F.Tube T)

def metric : MetricField 4 := g.pullback F.tube P.e.source P.e.open_source P.maps P.det

def transition : ChartTransition P.metric g where
  toFun := F.tube
  overlap := P.e.source
  isOpen_overlap := P.e.open_source
  subset_domain := Subset.rfl
  mapsTo := P.maps
  smooth := F.regular_tube.mono P.inStrip
  det_ne_zero := P.det
  isometry _ _ := rfl

theorem smooth_metric (hg : g.IsSmooth 2) : P.metric.IsSmooth 2 :=
  g.pullback_isSmooth F.tube P.e.source P.e.open_source P.maps P.det hg
    (F.regular_tube.mono P.inStrip)

theorem straight (t : ℝ) (ht : t ∈ Icc 0 T) : P.e.symm (F.c t) = axis t := by
  have he : P.e (axis t) = F.c t := (congrFun P.formula (axis t)).trans (F.tube_axis t)
  exact he ▸ P.e.left_inv (P.visit t ht)

theorem gamma_zero (hg : g.IsSmooth 1) {t : ℝ} (ht : axis t ∈ P.e.source) (a i j : Fin 4) :
    P.metric.christoffel a i j (axis t) = 0 :=
  F.pullback_zero hg P.e.open_source P.inStrip P.maps P.det ht a i j

/-- The pullback metric is constant on the line and the entire connection
vanishes there. Both assertions hold on two-sided germs at the ends. -/
theorem flat (hg : g.IsSmooth 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᶠ u in 𝓝 t, P.metric.val (axis u) = P.metric.val (axis 0) ∧
      ∀ a i j, P.metric.christoffel a i j (axis u) = 0 := by
  have h1 : g.IsSmooth 1 := fun i j => (hg i j).of_le (by norm_num)
  have hm : P.metric.IsSmooth 1 := fun i j => (P.smooth_metric hg i j).of_le (by norm_num)
  have hc : P.metric.val (axis t) = P.metric.val (axis 0) :=
    constant_metric_axis P.metric (convex_Icc 0 T) P.visit hm
      (fun u hu => P.gamma_zero h1 (P.visit u hu)) ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have ho := P.e.open_source.preimage continuous_axis
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show t ∈ axis ⁻¹' P.e.source
    from P.visit t ht))
  filter_upwards [Metric.ball_mem_nhds t hr] with u hu
  exact ⟨(constant_metric_axis P.metric (convex_ball t r) (fun _ hs => hr' hs)
    hm (fun _ hs => P.gamma_zero h1 (hr' hs)) (Metric.mem_ball_self hr) hu).trans hc,
    P.gamma_zero h1 (hr' hu)⟩

end Tube

end FermiJet
end
end PseudoRiemannian.Penrose
