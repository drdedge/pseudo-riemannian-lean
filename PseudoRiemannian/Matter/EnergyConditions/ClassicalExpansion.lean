import PseudoRiemannian.Matter.EnergyConditions.ClassicalSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicPairTrapped
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicExpansion
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundle

/-! # Classical criteria for trapping a spacelike two-surface -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Filter
open scoped Topology Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S)

section ExpansionSign

attribute [local irreducible] expansionIn patchAcceleration

private theorem Trapped.expansionIn_neg (h : L.Trapped) (s : S) (v : V)
    (hn : (A.atlas.chart (L.index s)).IsNull (L.point s) v)
    (hf : (A.coframe (L.index s)).IsFutureDirected (L.point s) v)
    (hN : ∀ i, (A.atlas.chart (L.index s)).inner (L.point s) v (L.tangent s s i) = 0) :
    L.expansionIn s v < 0 := by
  obtain ⟨θ, hθ, h'⟩ := h
  unfold point at hn hN
  have hn' := h' s v hn hf hN
  exact (congrFun (congrFun hθ.symm s) v).trans_lt hn'

/-- The expansion scales linearly with the initial normal. -/
theorem expansionIn_smul (s : S) (r : ℝ) (v : V) :
    L.expansionIn s (r • v) = r * L.expansionIn s v := by
  unfold expansionIn
  have he (i : Fin 2) :
      (A.atlas.chart (L.index s)).inner (L.point s) (L.patchAcceleration s i) (r • v) =
        r * (A.atlas.chart (L.index s)).inner (L.point s) (L.patchAcceleration s i) v :=
    (A.atlas.chart (L.index s)).inner_smul_right (L.point s) r (L.patchAcceleration s i) v
  simp_rw [he]
  rw [← Finset.mul_sum, mul_neg]

/-- One future null representative on each normal ray suffices to test trapping. -/
theorem trapped_iff_two_null_expansions (n : S → Bool → V)
    (hn : ∀ s b, (A.atlas.chart (L.index s)).IsNull (L.point s) (n s b))
    (hf : ∀ s b, (A.coframe (L.index s)).IsFutureDirected (L.point s) (n s b))
    (hN : ∀ s b i, (A.atlas.chart (L.index s)).inner (L.point s)
      (n s b) (L.tangent s s i) = 0)
    (ht : ∀ s, (A.atlas.chart (L.index s)).inner (L.point s) (n s false) (n s true) ≠ 0) :
    L.Trapped ↔ ∀ s b, L.expansionIn s (n s b) < 0 := by
  constructor
  · intro h s b
    exact Trapped.expansionIn_neg L h s (n s b) (hn s b) (hf s b) (hN s b)
  · intro h
    refine ⟨L.expansionIn, rfl, ?_⟩
    intro s v hv hvf hvN
    have hx : L.point s ∈ (A.atlas.chart (L.index s)).domain :=
      A.coord_mem_domain (L.inside s (L.centre s))
    change (A.atlas.chart (L.index s)).IsNull (L.point s) v at hv
    change ∀ i, (A.atlas.chart (L.index s)).inner (L.point s) v (L.tangent s s i) = 0 at hvN
    have hscale (b : Bool)
        (ho : (A.atlas.chart (L.index s)).inner (L.point s) v (n s b) = 0) :
        L.expansionIn s v < 0 := by
      obtain ⟨c, hc, rfl⟩ :=
        parallel_null (A.coframe (L.index s)) hx hv (hn s b) hvf (hf s b) ho
      rw [L.expansionIn_smul]
      exact mul_neg_of_pos_of_neg hc (h s b)
    rcases screen_dichotomy hx (n s false) (n s true) (L.tangent s s)
      (hn s false) (hn s true) (ht s) (hN s false) (hN s true) (L.orthonormal s) hv hvN
      with ho | ho
    · exact hscale false ho
    · exact hscale true ho

end ExpansionSign

namespace NormalGerms

variable {L} (N : L.NormalGerms)

private theorem patchVariation_tangent (s : S) {u : B}
    (hu : u ∈ (L.patch s).target) (i : Fin 2) :
    (fun ρ => (L.patchVariation s).tangent i ρ u) =
      L.tangent s ((L.patch s).symm u) i := by
  have hd := (L.param_smooth ((L.patch s).map_target hu)).differentiableAt (by norm_num)
  rw [(L.patch s).right_inv hu] at hd
  unfold tangent
  rw [(L.patch s).right_inv hu]
  ext ρ
  change fderiv ℝ (fun y => L.param s y ρ) u (Pi.single i 1) =
    fderiv ℝ (L.param s) u (Pi.single i 1) ρ
  rw [fderiv_pi (differentiableAt_pi.mp hd)]
  rfl

private theorem expansionIn_term (s : S) (b : Bool) (i : Fin 2) :
    let g := A.atlas.chart (L.index s)
    g.inner (L.point s) (L.patchAcceleration s i) (N.field s b s) =
      -g.inner (L.point s) (N.along (s,b) i) (L.tangent s s i) := by
  let F := L.patchVariation s
  let z := L.patch s s
  let U := N.field s b ∘ (L.patch s).symm
  let W := fun y ρ => F.tangent i ρ y
  have hz : z ∈ F.domain := (L.patch s).map_source (L.centre s)
  have hg : F.ambient.IsSmooth 1 := fun j k =>
    (A.atlas.smooth_chart (L.index s) j k).of_le (by norm_num)
  have hF : F.Regular 2 := contDiffOn_pi.mp (L.regular s)
  have he : (fun y => F.ambient.inner (F.point y) (U y) (W y)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [F.isOpen_domain.mem_nhds hz] with y hy
    have ht : W y = L.tangent s ((L.patch s).symm y) i := patchVariation_tangent s hy i
    rw [ht]
    exact N.normal s b _ ((L.patch s).map_target hy) i
  have hc := F.metric_compatibility hz hg (hF.of_le (by norm_num)) (U := U)
    (N.diff s b) (F.differentiableAt_tangent hz le_rfl hF i) i
  have hU : U z = N.field s b s := by
    simp only [U, z, Function.comp_apply, (L.patch s).left_inv (L.centre s)]
  have hW : W z = L.tangent s s i := by
    simpa only [W, F, z, (L.patch s).left_inv (L.centre s)] using
      (patchVariation_tangent (L := L) s hz i)
  have hp : F.point z = L.point s := L.param_apply (L.centre s)
  have hx : L.point s ∈ F.ambient.domain := A.coord_mem_domain (L.inside s (L.centre s))
  have ht (μ : Fin 4) : F.tangent i μ z = L.tangent s s i μ := congrFun hW μ
  have hD : (fun ρ => F.along U i ρ z) = N.along (s,b) i := by
    ext ρ
    simp only [Variation.along, along, hp, hU, ht, Finset.mul_sum]
    refine congrArg (_ + ·) ?_
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    change (A.atlas.chart (L.index s)).christoffel ρ μ ν (L.point s) * _ * _ = _
    ring
  change partialDeriv i (fun y => F.ambient.inner (F.point y) (U y) (W y)) z =
    F.ambient.inner (F.point z) (fun ρ => F.along U i ρ z) (W z) +
    F.ambient.inner (F.point z) (U z) (L.patchAcceleration s i) at hc
  rw [partialDeriv_congr_of_eventuallyEq i he, hU, hD, hW, hp,
    F.ambient.inner_symm hx (N.field s b s)] at hc
  have hzero : partialDeriv i (fun _ : B => (0 : ℝ)) z = 0 := by simp [partialDeriv]
  rw [hzero] at hc
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hc.symm)

/-- The derivative trace of a normal field agrees with the boundary expansion
of its value at the centre. Only the germ of the field along the surface is needed. -/
theorem expansion_eq_expansionIn (s : S) (b : Bool) :
    N.expansion (s,b) = L.expansionIn s (N.field s b s) := by
  unfold expansion expansionIn
  simp only [N.expansionIn_term s b, Finset.sum_neg_distrib, neg_neg]

/-- Both classical null second fundamental form traces must be negative at each centre. -/
theorem trapped_iff_expansion_neg :
    L.Trapped ↔ ∀ s b, N.expansion (s,b) < 0 := by
  simpa only [N.expansion_eq_expansionIn] using
    L.trapped_iff_two_null_expansions (fun s b => N.field s b s)
      (fun s b => N.null s b s (L.centre s)) N.future
      (fun s b => N.normal s b s (L.centre s)) (fun s => (N.transverse s false).ne)

end NormalGerms

private theorem inner_smul_left (g : MetricField 4) (x : V) (r : ℝ) (v w : V) :
    g.inner x (r • v) w = r * g.inner x v w :=
  g.inner_smul_left x r v w

private theorem inner_smul_right (g : MetricField 4) (x : V) (r : ℝ) (v w : V) :
    g.inner x v (r • w) = r * g.inner x v w :=
  g.inner_smul_right x r v w

private theorem inner_add_left (g : MetricField 4) (x u v w : V) :
    g.inner x (u + v) w = g.inner x u w + g.inner x v w :=
  g.inner_add_left x u v w

private theorem inner_add_right (g : MetricField 4) (x u v w : V) :
    g.inner x u (v + w) = g.inner x u v + g.inner x u w :=
  g.inner_add_right x u v w

/-- The unaveraged trace of the vector second fundamental form. Project
the sum of the two covariant accelerations onto the normal plane. -/
noncomputable def meanCurvatureVector (s : S) : V :=
  let g := A.atlas.chart (L.index s)
  let x := L.point s
  let E := L.tangent s s
  let a := ∑ i, L.patchAcceleration s i
  a + ∑ i, (-g.inner x a (E i)) • E i

theorem meanCurvatureVector_normal (s : S) (j : Fin 2) :
    (A.atlas.chart (L.index s)).inner (L.point s)
      (L.meanCurvatureVector s) (L.tangent s s j) = 0 := by
  have hE (i j : Fin 2) :
      (A.atlas.chart (L.index s)).inner (L.point s) (L.tangent s s i) (L.tangent s s j) =
        if i = j then 1 else 0 := L.orthonormal s i j
  unfold meanCurvatureVector
  dsimp only
  simp only [Fin.sum_univ_two, inner_add_left, inner_smul_left, hE]
  fin_cases j <;> norm_num

/-- For a normal, expansion is minus the metric pairing with the mean curvature vector. -/
theorem expansionIn_eq_neg_inner_meanCurvatureVector (s : S) (v : V)
    (hN : ∀ i, (A.atlas.chart (L.index s)).inner (L.point s) v (L.tangent s s i) = 0) :
    L.expansionIn s v =
      -(A.atlas.chart (L.index s)).inner (L.point s) (L.meanCurvatureVector s) v := by
  let g := A.atlas.chart (L.index s)
  have hx : L.point s ∈ g.domain := A.coord_mem_domain (L.inside s (L.centre s))
  have hN' (i : Fin 2) :
      (A.atlas.chart (L.index s)).inner (L.point s) (L.tangent s s i) v = 0 :=
    (g.inner_symm hx _ _).trans (hN i)
  unfold expansionIn meanCurvatureVector
  dsimp only
  simp only [Fin.sum_univ_two, inner_add_left, inner_smul_left, hN',
    mul_zero, add_zero]

private theorem normal_decompose {g : MetricField 4} {x u v z : V} {E : Fin 2 → V}
    (hx : x ∈ g.domain) (hu : g.IsNull x u) (hv : g.IsNull x v) (huv : g.inner x u v ≠ 0)
    (huE : ∀ i, g.inner x u (E i) = 0) (hvE : ∀ i, g.inner x v (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (hz : ∀ i, g.inner x z (E i) = 0) :
    z = (g.inner x z v / g.inner x u v) • u + (g.inner x z u / g.inner x u v) • v := by
  funext ρ
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => (Pi.single ρ 1 : V) μ * z ν
  have hP (w : V) : (fun ν => ∑ μ, w μ * P μ ν) = w ρ • z := by
    ext ν
    simp [P, Pi.single_apply, ite_mul, mul_ite, Pi.smul_apply, smul_eq_mul]
  have htrace : P.trace = z ρ := by
    simp [P, Matrix.trace, Matrix.diag_apply, Pi.single_apply, ite_mul]
  rw [g.trace_eq_null_screen hx u v E hu hv huv huE hvE hE] at htrace
  simp only [hP, inner_smul_left, hz, mul_zero, Finset.sum_const_zero, add_zero] at htrace
  change z ρ = (g.inner x z v / g.inner x u v) * u ρ +
    (g.inner x z u / g.inner x u v) * v ρ
  rw [← htrace]
  ring

section MeanCurvatureSign

attribute [local irreducible] expansionIn patchAcceleration meanCurvatureVector

/-- The mean curvature vector of a trapped surface is past-directed and
timelike at every point, and this condition also implies trapping. -/
theorem trapped_iff_meanCurvatureVector_pastTimelike :
    L.Trapped ↔ ∀ s,
      (A.atlas.chart (L.index s)).IsTimelike (L.point s) (L.meanCurvatureVector s) ∧
        (A.coframe (L.index s)).IsFutureDirected (L.point s) (-L.meanCurvatureVector s) := by
  constructor
  · intro h s
    let g := A.atlas.chart (L.index s)
    let x := L.point s
    let e := A.coframe (L.index s)
    let H := L.meanCurvatureVector s
    have hx : x ∈ g.domain := A.coord_mem_domain (L.inside s (L.centre s))
    obtain ⟨a, b, hab, _⟩ := NormalizedNull.exists_pair hx (L.orthonormal s)
      (e.frame_zero_isTimelike hx) (e.frame_zero_isFutureDirected hx)
    have hoa := a.property.2.2.1
    have hob := b.property.2.2.1
    have huv : g.inner x a.val b.val < 0 := by
      refine lt_of_le_of_ne (e.futureCausal_inner_nonpos hx a.property.1.isCausal
        b.property.1.isCausal a.property.2.1 b.property.2.1) ?_
      intro hzero
      obtain ⟨r, _, hr⟩ := parallel_null e hx a.property.1 b.property.1
        a.property.2.1 b.property.2.1 hzero
      exact hab (NormalizedNull.eq_of_smul a b (r := r) hr).1
    have hpos (v : V) (hn : g.IsNull x v) (hf : e.IsFutureDirected x v)
        (hN : ∀ i, g.inner x v (L.tangent s s i) = 0) : 0 < g.inner x H v := by
      have he := Trapped.expansionIn_neg L h s v hn hf hN
      rw [L.expansionIn_eq_neg_inner_meanCurvatureVector s v hN] at he
      exact neg_neg_iff_pos.mp he
    have hA := hpos a.val a.property.1 a.property.2.1 hoa
    have hB := hpos b.val b.property.1 b.property.2.1 hob
    let p := -(g.inner x H b.val / g.inner x a.val b.val)
    let q := -(g.inner x H a.val / g.inner x a.val b.val)
    have hp : 0 < p := neg_pos.mpr (div_neg_of_pos_of_neg hB huv)
    have hq : 0 < q := neg_pos.mpr (div_neg_of_pos_of_neg hA huv)
    have hH : H = -(p • a.val + q • b.val) := by
      simpa only [p, q, neg_smul, neg_add, neg_neg] using
        normal_decompose (z := H) hx a.property.1 b.property.1 huv.ne hoa hob
          (L.orthonormal s) (L.meanCurvatureVector_normal s)
    change g.IsTimelike x H ∧ e.IsFutureDirected x (-H)
    constructor
    · change g.inner x H H < 0
      have hinner : g.inner x H H = 2 * (p * q) * g.inner x a.val b.val := by
        conv_lhs => rw [hH]
        rw [← neg_one_smul ℝ (p • a.val + q • b.val)]
        simp only [inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, g.inner_symm hx b.val a.val, show g.inner x a.val a.val = 0 from a.property.1,
          show g.inner x b.val b.val = 0 from b.property.1, mul_zero, zero_add, add_zero]
        ring
      rw [hinner]
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (mul_pos hp hq)) huv
    · rw [hH, neg_neg]
      exact (a.property.2.1.smul hp).add (b.property.2.1.smul hq)
  · intro h
    refine ⟨L.expansionIn, rfl, ?_⟩
    intro s v hv hf hN
    let g := A.atlas.chart (L.index s)
    let x := L.point s
    let H := L.meanCurvatureVector s
    have hx : x ∈ g.domain := A.coord_mem_domain (L.inside s (L.centre s))
    change g.IsNull x v at hv
    change ∀ i, g.inner x v (L.tangent s s i) = 0 at hN
    have ht : g.IsTimelike x (-H) := by
      change g.inner x (-H) (-H) < 0
      rw [← neg_one_smul ℝ H, inner_smul_left, inner_smul_right, neg_one_mul,
        neg_one_mul, neg_neg]
      exact (h s).1
    have he := (SplitAtlas.null_future_iff_inner_neg (A.coframe (L.index s)) hx
      hv hf.ne_zero ht (h s).2).mp hf
    rw [← neg_one_smul ℝ H, inner_smul_right, neg_one_mul, g.inner_symm hx v H] at he
    rw [L.expansionIn_eq_neg_inner_meanCurvatureVector s v hN]
    exact he

end MeanCurvatureSign

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface

open Filter
open scoped Topology

local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EmbeddedSpacelikeSurface S)
  (N : L.toEventSurface.NormalGerms)

/-- The original spacelike parameters give the same expansion as the
orthonormal parameters used by the Penrose theorem. -/
theorem patchExpansion_eq (s : S) (b : Bool) :
    patchExpansion (A.atlas.chart (L.index s)) (L.param s)
      (N.field s b ∘ (L.patch s).symm) (L.patch s s) = N.expansion (s,b) := by
  let r := (L.frameChange s).symm
  have hr : DifferentiableAt ℝ (⇑r) (L.patch s s) :=
    (r : B →L[ℝ] B).differentiableAt
  have hv : r (L.patch s s) = L.toEventSurface.patch s s := by
    apply (L.frameChange s).injective
    exact ((L.frameChange s).apply_symm_apply _).trans (L.frameChange_centre s).symm
  have hq := (L.toEventSurface.param_smooth (L.toEventSurface.centre s)).differentiableAt
    (by norm_num)
  have hl : DifferentiableAt ℝ (N.field s b ∘ (L.toEventSurface.patch s).symm)
      (L.toEventSurface.patch s s) := differentiableAt_pi.mpr (N.diff s b)
  have hp : L.param s =ᶠ[𝓝 (L.patch s s)] L.toEventSurface.param s ∘ r :=
    Eventually.of_forall fun u => by
      simp only [Function.comp_apply, L.toEventSurface_param s, r, ContinuousLinearEquiv.apply_symm_apply]
  have hk : N.field s b ∘ (L.patch s).symm =ᶠ[𝓝 (L.patch s s)]
      (N.field s b ∘ (L.toEventSurface.patch s).symm) ∘ r :=
    Eventually.of_forall fun u => by
      simp only [Function.comp_apply, L.toEventSurface_patch_symm s, r,
        ContinuousLinearEquiv.apply_symm_apply]
  exact (patchExpansion_reparam hr hv hq hl hp hk (L.patchGramDet_pos s).ne'
    (L.toEventSurface.param_ortho s)).trans (N.traceIn_centre s b)

/-- Strict negativity of the two inverse-Gram traces in the original
parameters gives exactly the trapped hypothesis in the Penrose theorem. -/
theorem trapped_iff_patchExpansion_neg :
    L.toEventSurface.Trapped ↔ ∀ s b,
      patchExpansion (A.atlas.chart (L.index s)) (L.param s)
        (N.field s b ∘ (L.patch s).symm) (L.patch s s) < 0 := by
  simp only [L.patchExpansion_eq N, N.trapped_iff_expansion_neg]

end PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface
