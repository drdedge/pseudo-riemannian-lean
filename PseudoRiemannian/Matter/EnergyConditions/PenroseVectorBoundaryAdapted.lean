import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorBoundary
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorBoundaryHessian
import PseudoRiemannian.Matter.EnergyConditions.PenroseAdaptedSurface

/-!
# Vector boundary data from a C³ patch in a null Fermi chart

The same patch gives every test curve, including those that are not
coordinate axes. The symmetric matrix and its mixed terms come from
the actual Hessian of this parametrization in adapted coordinates.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals

open Set Filter
open scoped Topology Matrix ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {I : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem regular_in_chart (hL : L.RegularThree) (s : S) (i : ι)
    (hi : L.embed s ∈ (A.coord i).source) :
    ContDiffAt ℝ 3 (A.coord i ∘ L.embed ∘ (L.patch s).symm) (L.patch s s) := by
  let z := L.patch s s
  let W := L.embed ∘ (L.patch s).symm
  let e := A.atlas.transition (L.index s) i
  have hz : z ∈ (L.patch s).target := (L.patch s).map_source (L.centre s)
  have h0 : W z = L.embed s := congrArg L.embed ((L.patch s).left_inv (L.centre s))
  have hc : ContinuousAt W z := L.embedding.continuous.continuousAt.comp
    ((L.patch s).continuousAt_symm hz)
  have hF : ContDiffAt ℝ 3 (A.coord (L.index s) ∘ W) z := hL s
  have hU : W z ∈ (A.coord i).source := h0 ▸ hi
  have hV : W z ∈ (A.coord (L.index s)).source := by
    rw [h0]
    exact L.inside _ (L.centre s)
  have he : ContDiffAt ℝ 3 e.toFun ((A.coord (L.index s) ∘ W) z) :=
    e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds (A.overlap _ _ _ hV hU))
  apply (he.comp z hF).congr_of_eventuallyEq
  filter_upwards [hc ((A.coord _).open_source.mem_nhds hV),
    hc ((A.coord _).open_source.mem_nhds hU)] with y hy hy'
  exact (A.change _ _ _ hy hy').symm

private theorem line_extension (s : S) (i : ι) (hi : L.embed s ∈ (A.coord i).source)
    (hH : ContDiffAt ℝ 3 (A.coord i ∘ L.embed ∘ (L.patch s).symm) (L.patch s s))
    (y : B) :
    let H := A.coord i ∘ L.embed ∘ (L.patch s).symm
    ∃ p : ℝ → V, ContDiff ℝ 3 p ∧ p 0 = A.coord i (L.embed s) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), (A.coord i).symm (p u) ∈ range L.embed) ∧
      p =ᶠ[𝓝 0] fun t => H (L.patch s s + t • y) := by
  intro H
  let l := fun t : ℝ => L.patch s s + t • y
  have h0 : l 0 = L.patch s s := by simp [l]
  have hreg : ContDiff ℝ 3 l := by unfold l; fun_prop
  have hh : ContDiffAt ℝ 3 H (l 0) := by rw [h0]; exact hH
  obtain ⟨p,hp,he⟩ := extend_curve_germ (hh.comp 0 hreg.contDiffAt)
  have hs : (L.patch s).symm (l 0) = s := by rw [h0, (L.patch s).left_inv (L.centre s)]
  refine ⟨p,hp,?_,?_,he⟩
  · simpa only [Function.comp_apply,H,hs] using he.eq_of_nhds
  · let c := L.embed ∘ (L.patch s).symm ∘ l
    have hc : ContinuousAt c 0 := L.embedding.continuous.continuousAt.comp
      (((L.patch s).continuousAt_symm
        (by rw [h0]; exact (L.patch s).map_source (L.centre s))).comp hreg.continuous.continuousAt)
    have hsrc : c 0 ∈ (A.coord i).source := by simpa only [c,Function.comp_apply,hs] using hi
    filter_upwards [he, hc ((A.coord i).open_source.mem_nhds hsrc)] with u hu hcu
    rw [hu]
    change (A.coord i).symm (A.coord i (c u)) ∈ range L.embed
    rw [(A.coord i).left_inv hcu]
    exact mem_range_self _

private theorem shape_trace (F : I.Fermi a γ T) {H : B → V} {z : B}
    (hH : ContDiffAt ℝ 3 H z)
    (he : ∀ j, F.p j =ᶠ[𝓝 0] fun t => H (z + t • Pi.single j (1 : ℝ))) :
    let M := surfaceShape (A.atlas.chart F.i) F.x F.k H z
    M 0 0 + M 1 1 = I.expansion a := by
  let G := A.atlas.chart F.i
  have heq (j : Fin 2) :
      surfaceShape G F.x F.k H z j j = -G.inner F.x (F.acc j) F.k := by
    have hacc := (F.second j).deriv.symm.trans (surface_line_jet hH _ (he j)).2
    rw [hacc]
    rfl
  intro M
  have htrace : G.inner F.x (F.acc 0) F.k + G.inner F.x (F.acc 1) F.k = -I.expansion a :=
    (Fin.sum_univ_two _).symm.trans F.trace_eq
  change surfaceShape G _ _ _ _ 0 0 + surfaceShape G _ _ _ _ 1 1 = _
  rw [heq, heq, ← neg_add, htrace, neg_neg]

/-- The shape matrix, its symmetry and trace, and edge curves realizing
its quadratic form for every initial profile follow from the same
adapted chart used in the scalar argument. -/
theorem vectorBoundary_of_adapted (I : L.InitialNormals) (hL : L.RegularThree)
    (h : I.data.Segment a γ T) (hT : 0 ≤ T) (had : A.Adapted γ T) :
    ∃ (F : I.Fermi a γ T) (M : M₂), Mᵀ = M ∧ M 0 0 + M 1 1 = I.expansion a ∧
      F.VectorBoundary M := by
  obtain ⟨F,hedge⟩ := I.fermi_edges_of_adapted hL h hT had
  let H := A.coord F.i ∘ L.embed ∘ (L.patch a.1).symm
  let z := L.patch a.1 a.1
  have h0 : γ 0 = L.embed a.1 := h.1
  have hi : L.embed a.1 ∈ (A.coord F.i).source := h0 ▸ F.inside 0 (left_mem_Icc.mpr hT)
  have hx : A.coord F.i (L.embed a.1) = F.x := by
    simpa only [h0,zero_smul,add_zero] using F.straight 0 (left_mem_Icc.mpr hT)
  have hH : ContDiffAt ℝ 3 H z := regular_in_chart hL a.1 F.i hi
  have hv (j : Fin 2) : fderiv ℝ H z (Pi.single j 1) = F.E j :=
    (surface_line_jet hH _ (hedge j)).1.unique (F.tangent j)
  refine ⟨F,surfaceShape (A.atlas.chart F.i) F.x F.k H z,
    surfaceShape_symmetric _ _ _ hH,shape_trace F hH hedge,?_⟩
  intro y
  obtain ⟨p,hp,hp0,hmem,he⟩ := line_extension a.1 F.i hi hH y
  refine ⟨p,hp,hp0.trans hx,hmem,?_,surfaceShape_acceleration _ _ _ hH y he⟩
  change HasDerivAt p (∑ j, y j • F.E j) 0
  rw [← surface_line_velocity (fderiv ℝ H z) F.E hv y]
  exact (surface_line_jet hH y he).1

end PseudoRiemannian.Penrose.Surface.InitialNormals
