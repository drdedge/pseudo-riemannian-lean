import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalData

/-! # Shrinking a Fermi tube to a regular chart on every actual overlap -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology FermiJet
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}

/-- Regularity and nonsingularity persist on a neighbourhood in parameter space. -/
private theorem regular_near {f : V → V} {x : V} (hs : ContDiffAt ℝ 3 f x)
    (hd : (jacobian f x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y ∧ (jacobian f y).det ≠ 0 := by
  have he (y : V) (hy : ContDiffAt ℝ 3 f y) : (jacobian f y).det = (fderiv ℝ f y).det := by
    rw [tube_jacobian (hy.differentiableAt (by norm_num)), LinearMap.det_toMatrix']
  have hc : ContinuousAt (fun y => (fderiv ℝ f y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hs.continuousAt_fderiv (by norm_num))
  rw [he x hs] at hd
  filter_upwards [hs.eventually (by norm_num), hc.eventually_ne hd] with y hy hn
  exact ⟨hy, by rw [he y hy]; exact hn⟩

/-- Apply the inverse function theorem to the actual overlap map. -/
private theorem regular_inverse (f : OpenPartialHomeomorph V V) {x : V} (hx : x ∈ f.target)
    (hs : ContDiffAt ℝ 3 f (f.symm x)) (hd : (jacobian f (f.symm x)).det ≠ 0) :
    ContDiffAt ℝ 3 f.symm x ∧ (jacobian f.symm x).det ≠ 0 := by
  obtain ⟨L,hL⟩ := linear_equiv_of_jacobian (hs.differentiableAt (by norm_num)) hd
  have hi := f.hasFDerivAt_symm hx hL
  refine ⟨f.contDiffAt_symm hx hL hs, ?_⟩
  rw [tube_jacobian hi.differentiableAt, hi.fderiv, LinearMap.det_toMatrix']
  exact L.symm.toLinearEquiv.isUnit_det'.ne_zero

/-- One old chart with a regular representative suffices at each point.
On the actual overlap all other representatives are its postcompositions. -/
private theorem regular_forward {e : OpenPartialHomeomorph V M} {x : V} {i j : ι}
    (hx : x ∈ e.source) (hi : e x ∈ (A.coord i).source) (hj : e x ∈ (A.coord j).source)
    (hs : ContDiffAt ℝ 3 (A.coord i ∘ e) x) (hd : (jacobian (A.coord i ∘ e) x).det ≠ 0) :
    ContDiffAt ℝ 3 (A.coord j ∘ e) x ∧ (jacobian (A.coord j ∘ e) x).det ≠ 0 := by
  let f := A.coord i ∘ e
  let τ := A.atlas.transition i j
  have hτ : f x ∈ τ.overlap := A.overlap i j _ hi hj
  have ht := τ.smooth.contDiffAt (τ.isOpen_overlap.mem_nhds hτ)
  have hg : A.coord j ∘ e =ᶠ[𝓝 x] τ.toFun ∘ f := by
    filter_upwards [(e.continuousAt hx).eventually ((A.coord i).open_source.eventually_mem hi),
      (e.continuousAt hx).eventually ((A.coord j).open_source.eventually_mem hj)] with y hy hy'
    exact (A.change i j _ hy hy').symm
  refine ⟨(ht.comp x hs).congr_of_eventuallyEq hg, ?_⟩
  have hJ : jacobian (A.coord j ∘ e) x = jacobian τ.toFun (f x) * jacobian f x := by
    ext a b
    have he : (fun z => (A.coord j ∘ e) z a) =ᶠ[𝓝 x] fun z => τ.toFun (f z) a :=
      hg.mono fun z hz => congrFun hz a
    change partialDeriv b (fun z => (A.coord j ∘ e) z a) x = _
    rw [show partialDeriv b (fun z => (A.coord j ∘ e) z a) x =
        partialDeriv b (fun z => τ.toFun (f z) a) x by
      unfold partialDeriv
      rw [he.fderiv_eq]]
    rw [partialDeriv_comp b ((contDiffAt_pi.mp ht a).differentiableAt (by norm_num))
      (hs.differentiableAt (by norm_num)), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hJ, Matrix.det_mul]
  exact mul_ne_zero (τ.det_ne_zero _ hτ) hd

private theorem regular_backward {e : OpenPartialHomeomorph V M}
    (hf : ∀ i y, y ∈ e.source → e y ∈ (A.coord i).source →
      ContDiffAt ℝ 3 (A.coord i ∘ e) y ∧ (jacobian (A.coord i ∘ e) y).det ≠ 0)
    (i : ι) (x : V) (hx : x ∈ (A.coord i).target) (he : (A.coord i).symm x ∈ e.target) :
    ContDiffAt ℝ 3 (e.symm ∘ (A.coord i).symm) x ∧
      (jacobian (e.symm ∘ (A.coord i).symm) x).det ≠ 0 := by
  let f := e.trans (A.coord i)
  have ht : x ∈ f.target := ⟨hx,he⟩
  have hy := f.map_target ht
  have hh := hf i (f.symm x) hy.1 hy.2
  exact regular_inverse f ht hh.1 hh.2

/-- Restrict to the open locus where a regular representative exists.
The restriction has the original forward map, so all prescribed jets,
including their two-sided endpoint germs, are retained. -/
theorem SplicedTube.regularChart {γ : ℝ → M} {T : ℝ} {e : OpenPartialHomeomorph V M}
    (h : A.SplicedTube γ T e) (hr : A.RegularAxis T e) :
    ∃ D : A.RegularChart, A.SplicedTube γ T D.e := by
  let U := interior {y : V | ∃ i, e y ∈ (A.coord i).source ∧
    ContDiffAt ℝ 3 (A.coord i ∘ e) y ∧ (jacobian (A.coord i ∘ e) y).det ≠ 0}
  let d := e.restr U
  have hd : d.source = e.source ∩ U := e.restr_source' U isOpen_interior
  have hf (j : ι) (y : V) (hy : y ∈ d.source) (hj : d y ∈ (A.coord j).source) :
      ContDiffAt ℝ 3 (A.coord j ∘ d) y ∧ (jacobian (A.coord j ∘ d) y).det ≠ 0 := by
    rw [hd] at hy
    obtain ⟨i,hi,hs,hn⟩ := interior_subset hy.2
    exact regular_forward (e := e) hy.1 hi hj hs hn
  refine ⟨⟨d,hf,regular_backward hf⟩,h.1,?_⟩
  intro t ht
  have hm : axis t ∈ U := by
    obtain ⟨i,hi,hs,hn⟩ := hr t ht
    have hx := (h.2 t ht).self_of_nhds.1
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(e.continuousAt hx).eventually ((A.coord i).open_source.eventually_mem hi),
      regular_near hs hn] with y hy hreg
    exact ⟨i,hy,hreg⟩
  have hu : ∀ᶠ u in 𝓝 t, axis u ∈ U :=
    continuous_axis.continuousAt (isOpen_interior.mem_nhds hm)
  filter_upwards [h.2 t ht,hu] with u hg hu'
  refine ⟨?_,hg.2⟩
  rw [hd]
  exact ⟨hg.1,hu'⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
