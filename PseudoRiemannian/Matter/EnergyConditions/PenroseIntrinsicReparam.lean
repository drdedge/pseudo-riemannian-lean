import PseudoRiemannian.Matter.EnergyConditions.PenroseNextSurface

/-! # Compatibility of the centred surface coordinates

Project the embedded patch onto its two orthonormal central directions.
The projection after parametrization has identity derivative at the centre.
Its local inverse recovers surface coordinates from ambient coordinates.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {S : Type*} [TopologicalSpace S]
  {A : SpacetimeAtlas M ι} (L : A.EventSurface S) {s t y : S}

noncomputable def param (s : S) : B → V :=
  A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm

noncomputable def reparam (s t : S) : B → B := L.patch t ∘ (L.patch s).symm

theorem param_apply (h : y ∈ (L.patch s).source) :
    L.param s (L.patch s y) = A.coord (L.index s) (L.embed y) := by
  simp only [param, Function.comp_apply, (L.patch s).left_inv h]

theorem reparam_apply (t : S) (h : y ∈ (L.patch s).source) :
    L.reparam s t (L.patch s y) = L.patch t y := by
  simp only [reparam, Function.comp_apply, (L.patch s).left_inv h]

theorem param_smooth (h : y ∈ (L.patch s).source) :
    ContDiffAt ℝ 2 (L.param s) (L.patch s y) :=
  (L.regular s).contDiffAt ((L.patch s).open_target.mem_nhds ((L.patch s).map_source h))

theorem symm_tendsto (h : y ∈ (L.patch s).source) :
    Tendsto (L.patch s).symm (𝓝 (L.patch s y)) (𝓝 y) := by
  have ht := ((L.patch s).symm.continuousAt ((L.patch s).map_source h)).tendsto
  rwa [(L.patch s).left_inv h] at ht

theorem reparam_tendsto (hs : y ∈ (L.patch s).source) (ht : y ∈ (L.patch t).source) :
    Tendsto (L.reparam s t) (𝓝 (L.patch s y)) (𝓝 (L.patch t y)) :=
  ((L.patch t).continuousAt ht).tendsto.comp (L.symm_tendsto hs)

theorem reparam_germ_at (hs : y ∈ (L.patch s).source) (ht : y ∈ (L.patch t).source) :
    L.param t ∘ L.reparam s t =ᶠ[𝓝 (L.patch s y)]
      (A.atlas.transition (L.index s) (L.index t)).toFun ∘ L.param s := by
  filter_upwards [(L.symm_tendsto hs).eventually ((L.patch s).open_source.eventually_mem hs),
    (L.symm_tendsto hs).eventually ((L.patch t).open_source.eventually_mem ht)] with u hu hv
  exact (L.param_apply hv).trans (A.change _ _ _ (L.inside s hu) (L.inside t hv)).symm

theorem reparam_germ (h : t ∈ (L.patch s).source) :
    L.param t ∘ L.reparam s t =ᶠ[𝓝 (L.patch s t)]
      (A.atlas.transition (L.index s) (L.index t)).toFun ∘ L.param s :=
  L.reparam_germ_at h (L.centre t)

private noncomputable def project (s : S) : V →L[ℝ] B :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => (A.atlas.chart (L.index s)).inner (L.point s) v (L.tangent s s i)
      map_add' := fun v w => funext fun _ => MetricField.inner_add_left _ _ v w _
      map_smul' := fun r v => funext fun _ => MetricField.inner_smul_left _ _ r v _ }

private theorem project_deriv (s : S) :
    HasFDerivAt (L.project s ∘ L.param s)
      (ContinuousLinearEquiv.refl ℝ B : B →L[ℝ] B) (L.patch s s) := by
  have h := (L.project s).hasFDerivAt.comp (L.patch s s)
    ((L.param_smooth (L.centre s)).differentiableAt (by norm_num)).hasFDerivAt
  have he : (L.project s).comp (fderiv ℝ (L.param s) (L.patch s s)) =
      (ContinuousLinearEquiv.refl ℝ B : B →L[ℝ] B) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    have hi (i : Fin 2) :
        (L.project s).comp (fderiv ℝ (L.param s) (L.patch s s)) (Pi.single i 1) =
          Pi.single i 1 := by
      funext j
      simp only [Pi.single_apply, eq_comm (a := j) (b := i)]
      exact L.orthonormal s i j
    rw [hi, hi]
    rfl
  rw [he] at h
  exact h

theorem param_recovery (s : S) :
    ∃ q : V → B, ContDiffAt ℝ 2 q (L.param s (L.patch s s)) ∧
      q ∘ L.param s =ᶠ[𝓝 (L.patch s s)] id := by
  have h : ContDiffAt ℝ 2 (L.project s ∘ L.param s) (L.patch s s) :=
    (L.project s).contDiff.contDiffAt.comp _ (L.param_smooth (L.centre s))
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := h.toOpenPartialHomeomorph _ (L.project_deriv s) hn
  have hx : L.patch s s ∈ e.source := h.mem_toOpenPartialHomeomorph_source (L.project_deriv s) hn
  refine ⟨e.symm ∘ L.project s, ?_, ?_⟩
  · exact (h.to_localInverse (L.project_deriv s) hn).comp (f := ⇑(L.project s))
      (L.param s (L.patch s s)) (L.project s).contDiff.contDiffAt
  · filter_upwards [e.open_source.mem_nhds hx] with u hu
    exact e.left_inv hu

private theorem change_smooth (hs : y ∈ (L.patch s).source) (ht : y ∈ (L.patch t).source) :
    ContDiffAt ℝ 2 (A.atlas.transition (L.index s) (L.index t)).toFun
      (L.param s (L.patch s y)) := by
  rw [L.param_apply hs]
  let e := A.atlas.transition (L.index s) (L.index t)
  exact (e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds
    (A.overlap _ _ _ (L.inside s hs) (L.inside t ht)))).of_le (by norm_num)

private theorem reparam_of_recovery (hs : y ∈ (L.patch s).source) (ht : y ∈ (L.patch t).source)
    {q : V → B} (hq : ContDiffAt ℝ 2 q (L.param t (L.patch t y)))
    (he : q ∘ L.param t =ᶠ[𝓝 (L.patch t y)] id) :
    ContDiffAt ℝ 2 (L.reparam s t) (L.patch s y) := by
  have hc := L.reparam_germ_at hs ht
  have h := (L.change_smooth hs ht).comp _ (L.param_smooth hs)
  have hx := hc.eq_of_nhds
  rw [Function.comp_apply, L.reparam_apply t hs] at hx
  rw [hx] at hq
  apply (hq.comp _ h).congr_of_eventuallyEq
  filter_upwards [hc, he.comp_tendsto (L.reparam_tendsto hs ht)] with u hu hv
  rw [Function.comp_apply, ← hu]
  exact hv.symm

theorem reparam_smooth (h : t ∈ (L.patch s).source) :
    ContDiffAt ℝ 2 (L.reparam s t) (L.patch s t) := by
  obtain ⟨q,hq,he⟩ := L.param_recovery t
  exact L.reparam_of_recovery h (L.centre t) hq he

theorem reparam_smooth_near (s : S) :
    ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 (L.reparam t s) (L.patch t t) := by
  obtain ⟨q,hq,he⟩ := L.param_recovery s
  have hp := ((L.patch s).continuousAt (L.centre s)).tendsto
  have ha := (L.param_smooth (L.centre s)).continuousAt.tendsto.comp hp
  filter_upwards [(L.patch s).open_source.mem_nhds (L.centre s),
    ha.eventually (hq.eventually (by norm_num)), hp.eventually (eventually_eventually_nhds.mpr he)]
    with t ht hqt het
  exact L.reparam_of_recovery (L.centre t) ht hqt het

theorem reparam_tangent_at (hs : y ∈ (L.patch s).source) (ht : y ∈ (L.patch t).source)
    (hr : ContDiffAt ℝ 2 (L.reparam s t) (L.patch s y)) (v : B) :
    fderiv ℝ (L.param t) (L.patch t y) (fderiv ℝ (L.reparam s t) (L.patch s y) v) =
      fderiv ℝ (A.atlas.transition (L.index s) (L.index t)).toFun (L.param s (L.patch s y))
        (fderiv ℝ (L.param s) (L.patch s y) v) := by
  have hd := (L.param_smooth ht).differentiableAt (by norm_num)
  rw [← L.reparam_apply t hs] at hd
  have ha := hd.hasFDerivAt.comp _ (hr.differentiableAt (by norm_num)).hasFDerivAt
  have hb := ((L.change_smooth hs ht).differentiableAt (by norm_num)).hasFDerivAt.comp _
    ((L.param_smooth hs).differentiableAt (by norm_num)).hasFDerivAt
  have he := ha.unique (hb.congr_of_eventuallyEq (L.reparam_germ_at hs ht))
  rw [L.reparam_apply t hs] at he
  exact DFunLike.congr_fun he v

theorem reparam_tangent (h : t ∈ (L.patch s).source) (v : B) :
    fderiv ℝ (L.param t) (L.patch t t) (fderiv ℝ (L.reparam s t) (L.patch s t) v) =
      fderiv ℝ (A.atlas.transition (L.index s) (L.index t)).toFun (L.param s (L.patch s t))
        (fderiv ℝ (L.param s) (L.patch s t) v) :=
  L.reparam_tangent_at h (L.centre t) (L.reparam_smooth h) v

theorem reparam_injective (s : S) :
    ∀ᶠ t in 𝓝 s, Function.Injective (fderiv ℝ (L.reparam s t) (L.patch s t)) := by
  filter_upwards [L.reparam_smooth_near s, (L.patch s).open_source.mem_nhds (L.centre s)]
    with t ht hs
  have h := ht.differentiableAt (by norm_num)
  rw [← L.reparam_apply t hs] at h
  have hd := h.hasFDerivAt.comp _ ((L.reparam_smooth hs).differentiableAt (by norm_num)).hasFDerivAt
  have hg : L.reparam t s ∘ L.reparam s t =ᶠ[𝓝 (L.patch s t)] id := by
    filter_upwards [(L.symm_tendsto hs).eventually
      ((L.patch t).open_source.eventually_mem (L.centre t)),
      (L.patch s).open_target.mem_nhds ((L.patch s).map_source hs)] with u hu hv
    exact (L.reparam_apply s hu).trans ((L.patch s).right_inv hv)
  have he := hd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hg)
  intro v w hvw
  have heq := congrArg (fderiv ℝ (L.reparam t s) (L.reparam s t (L.patch s t))) hvw
  exact (DFunLike.congr_fun he v).symm.trans (heq.trans (DFunLike.congr_fun he w))

/-- In a neighbourhood of each centre, switching to the patch centred at
the new point preserves the entire two-dimensional tangent plane. -/
theorem reparam_bijective (s : S) :
    ∀ᶠ t in 𝓝 s, Function.Bijective (fderiv ℝ (L.reparam s t) (L.patch s t)) := by
  filter_upwards [L.reparam_injective s] with t ht
  exact ⟨ht, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (L.reparam s t) (L.patch s t)).toLinearMap)).mp ht⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
