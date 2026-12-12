import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalNeighbourhood

/-!
# Recovering causal reachability by approaching from the timelike past

A short coordinate line in the direction of the time frame approaches
the initial event from its strict radial past. If every such past point
also lies in the radial past of the final event, continuity gives both
closed future cone inequalities for the limiting radial vector.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {i : ι} {D : Set V} (P : NormalPatch (A.atlas.chart i) D)

private theorem radial_past_approach (hc : A.ContinuousTimeCoframe)
    {x : V} (hx : x ∈ D) :
    ∃ c : ℝ → V, Tendsto c (𝓝[<] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[<] (0 : ℝ), c t ∈ D ∧ A.RadialFuture P (c t) x := by
  let v : V := fun μ => (A.coframe i).frame x μ 0
  let c : ℝ → V := fun t => x + t • v
  have h0 : c 0 = x := by simp [c]
  have hd (s : ℝ) : HasDerivAt c v s :=
    (((hasDerivAt_id' s).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have ht : Tendsto c (𝓝 0) (𝓝 x) := h0 ▸ (hd 0).continuousAt.tendsto
  have htarget : x ∈ (A.coord i).target := by rw [A.target]; exact P.domain hx
  obtain ⟨ε,hε,U,_,hv,hcone⟩ := A.future_cone_nhds hc (i := i) (v := v) htarget
    ((A.coframe i).frame_zero_isTimelike (P.domain hx))
    ((A.coframe i).frame_zero_isFutureDirected (P.domain hx))
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ D ∩ Metric.ball x ε :=
    ht (inter_mem (P.isOpen.mem_nhds hx) (Metric.ball_mem_nhds _ hε))
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hsub⟩ := (nhds_basis_Ioo (0 : ℝ)).mem_iff.mp hnear
  refine ⟨c, ht.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ha] with t h
  have hm (s : ℝ) (hs : s ∈ Icc t 0) : c s ∈ D ∩ Metric.ball x ε :=
    hsub (show s ∈ Ioo a b from ⟨h.1.trans_le hs.1, hs.2.trans_lt hb⟩)
  have hD := (hm t (left_mem_Icc.mpr h.2.le)).1
  refine ⟨hD, ?_⟩
  have hstep : A.RadialFuture P (c t) (c 0) := by
    refine A.radial_step P hc hD (c := c) h.2 (fun s hs => (hm s hs).1) ?_ (.inl rfl)
    intro s hs
    rw [(hd s).deriv]
    exact ⟨(hd s).differentiableAt, (hcone _ (hm s hs).2 v hv).2⟩
  rwa [h0] at hstep

/-- Inclusion of the strict radial pasts inside a normal patch implies
causal reachability between the corresponding events. -/
theorem radial_reaches_of_push (ho : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hpush : ∀ z ∈ D, A.RadialFuture P z x → A.RadialFuture P z y) :
    A.Reaches ((A.coord i).symm x) ((A.coord i).symm y) := by
  obtain ⟨c,ht,hpast⟩ := A.radial_past_approach P hc hx
  have hfuture : ∀ᶠ t in 𝓝[<] (0 : ℝ), A.RadialFuture P (c t) y :=
    hpast.mono fun _ h => hpush _ h.1 h.2
  have hR : ContinuousOn (fun z => P.R z y) D :=
    P.continuous.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hz => ⟨hz,hy⟩)
  have hm : MapsTo (fun _ => y) D (A.atlas.chart i).domain := fun _ _ => P.domain hy
  have hE := (A.energy_cont (i := i) continuousOn_const hR hm).continuousAt
    (P.isOpen.mem_nhds hx)
  have hT := (A.timeRow_cont hc (i := i) continuousOn_const hR hm).continuousAt
    (P.isOpen.mem_nhds hx)
  exact A.radial_reaches P ho hc hx hy
    (le_of_tendsto (hE.tendsto.comp ht) (hfuture.mono fun _ h => h.1.isCausal))
    (ge_of_tendsto (hT.tendsto.comp ht) (hfuture.mono fun _ h => le_of_lt h.2))

end PseudoRiemannian.Penrose.SpacetimeAtlas
