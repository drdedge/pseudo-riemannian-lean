import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapLifetime
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapStraight
import PseudoRiemannian.Matter.EnergyConditions.PenroseTheorem

/-! # Every Milne normal segment lies in a single adapted chart -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {A : SplitAtlas X S} {C : TrapChart A}

namespace TrapChart.RayCharts

private theorem val_const (s : S) {x y : V}
    (hx : x ∈ (A.atlas.chart (C.index s)).domain)
    (hy : y ∈ (A.atlas.chart (C.index s)).domain) :
    (A.atlas.chart (C.index s)).val x = (A.atlas.chart (C.index s)).val y := by
  ext i j
  have he := (C.metric s x hx (Pi.single i 1) (Pi.single j 1)).trans
    (C.metric s y hy _ _).symm
  simpa [MetricField.inner, Pi.single_apply] using he

variable (D : C.RayCharts)
include D

/-- The angular pair cannot leave its initial chart. On every prefix
inside that chart the flat geodesic equation forces both angles to be
constant. Closedness and the openness of the patch prolong this property. -/
theorem fixed_angles {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
    (h : C.normals.data.Segment a γ T) :
    ∀ t ∈ Icc 0 T, (γ t).2.2 = a.1 := by
  let i := C.index a.1
  let F := {t | (γ t).2.2 = a.1}
  have hf : ContinuousOn (fun t => (γ t).2.2) (Icc 0 T) :=
    fun t ht => (h.2.2 t ht).1.snd.snd.continuousWithinAt
  have hcl : IsClosed (F ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := a.1))
  have hin (t : ℝ) (ht : t ∈ F) : γ t ∈ (A.coord i).source := by
    rw [D.source, show (γ t).2.2 = a.1 from ht]
    unfold i
    rw [D.idx]
    exact C.centre a.1
  have hz : 0 ∈ F := by
    change (γ 0).2.2 = a.1
    rw [h.1]
    rfl
  suffices hall : Icc 0 T ⊆ F from fun _ ht => hall ht
  apply hcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hz
  intro t ht hp
  have he := hin t (hp (right_mem_Icc.mpr ht.1))
  have hn : γ ⁻¹' (A.coord i).source ∈ 𝓝[>] t :=
    mem_nhdsWithin_of_mem_nhds ((h.2.2 t (Ico_subset_Icc_self ht)).1
      ((A.coord i).open_source.mem_nhds he))
  obtain ⟨u,hu,hu'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mp hn
  refine (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mpr ⟨u,hu,?_⟩
  intro r hr
  apply D.fixed_angles_on_prefix h ⟨ht.1.trans hr.1.le,hr.2.le.trans hu.2⟩
  intro v hv
  rcases le_or_gt v t with hv' | hv'
  · exact hin v (hp ⟨hv.1,hv'⟩)
  · exact hu' ⟨hv',hv.2.trans_lt hr.2⟩

/-- Normal segments have adapted coordinates by angular rigidity alone. -/
theorem adapted {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
    (h : C.normals.data.Segment a γ T) : A.Adapted γ T := by
  let i := C.index a.1
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : γ t ∈ (A.coord i).source := by
    rw [D.source, D.fixed_angles h t ht]
    unfold i
    rw [D.idx]
    exact C.centre a.1
  let x := torusLift (C.patch a.1 a.1)
  let k := normal a.2 (C.patch a.1 a.1 0)
  have hz : A.coord i (γ 0) = x := by
    rw [h.1]
    exact C.lift a.1 _ (C.centre _)
  have hx : x ∈ (A.atlas.chart i).domain := by
    rw [← hz, ← A.target, h.1]
    exact (A.coord i).map_source (C.inside a.1 (C.centre _))
  have hd : deriv (A.coord i ∘ γ) 0 = k := h.2.1.deriv
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) : A.coord i (γ t) = x + t • k :=
    straight_prefix h ht (fun u hu => hs u (Icc_subset_Icc_right ht.2 hu))
  refine ⟨i, hs, ?_⟩
  dsimp only
  rw [hz, hd]
  refine ⟨hl, ?_⟩
  intro t ht
  have hm : x + t • k ∈ (A.atlas.chart i).domain := by
    rw [← hl t ht, ← A.target]
    exact (A.coord i).map_source (hs t ht)
  have hc : ContinuousAt (fun u : ℝ => x + u • k) t := by fun_prop
  filter_upwards [hc ((A.atlas.chart i).isOpen_domain.mem_nhds hm)] with u hu
  exact ⟨val_const (C := C) a.1 hu hx, C.gamma a.1 _ hu⟩

theorem nullArc (a : S × Bool) {T : ℝ} (hT : T < 1) : A.NullArc (ray a) 0 T := by
  intro r hr
  have h := (D.segment a hT).2.2 r hr
  refine ⟨h.1, ?_⟩
  intro i hi
  have hg := h.2 i hi
  refine ⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩
  have hx : (A.coord i ∘ ray a) r ∈ (A.atlas.chart i).domain := by
    rw [← A.target]
    exact (A.coord i).map_source hi
  have hk := C.clock i
  rw [D.idx, id_eq] at hk
  unfold OrthonormalCoframe.IsFutureDirected
  rw [hk _ hx, (D.ray_deriv i a (hr.2.trans_lt hT)).deriv]
  exact Real.cosh_pos _

/-- Direct realization of the incompleteness conclusion. Each of the two
normal families has exact maximal lifetime one, strictly less than the
general comparison bound two. -/
theorem finiteLifetime : C.normals.FiniteLifetime C.normals.expansion := by
  let a : S × Bool := ⟨(0,0),true⟩
  refine ⟨a, 1, ?_, ray a, ?_, ?_, ?_⟩
  · rw [C.expansion_eq a]
    norm_num [Set.mem_Ioc]
  · exact fun _ ht => ⟨D.segment a ht.2, D.nullArc a ht.2⟩
  · exact fun _ ht _ h => (D.lifetime_lt_one h).not_ge ht
  · exact fun _ _ h _ hr hrt => (D.agrees h hr hrt).symm

end TrapChart.RayCharts
end
end PseudoRiemannian.Penrose.Milne
