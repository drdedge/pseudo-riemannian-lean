import PseudoRiemannian.Examples.FLRWCore

/-!
# The FLRW sphere at `t = −1`, `|x| = 2` is trapped

The canonical charts of `FM` are restrictions of
the identity, so the chart metric is `fG` and coordinate lifts are the identity
(`coordinateLift_eq`). The parametrized sphere has tangents `τ` with `τ⁰ = 0`, `x·τ' = 0`
(read off from `t ≡ −1`, `|x|² ≡ 4` along the patch). For the ambient fields
`K_c(z) = (1, (c/2) z')`, `c = ±1`, which are null, future and normal along the surface,
the library identity `patchExpansion_eq_neg_inner_meanCurvatureVector` turns the expansion
into the trace `Σᵢ g(∇_{τᵢ} K, τᵢ)`. Each term equals `g(dK τ, τ) + ½ K^σ ∂_σ g(τ,τ)`
(`inner_christoffel`), which evaluates to `c/2 + ȧ = c/2 − 2/3`. Hence the null expansions
are `c − 4/3 ∈ {−1/3, −7/3}`, both negative, and the library's
`trapped_iff_two_null_expansions` / `normalizedExpansions_iff_trapped` conclude.
All helper declarations live in `FLRWWitness.TrappedAux`.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.FLRWWitness

namespace TrappedAux

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

theorem chart_apply (i p : FM) : chartAt V i p = p.1 := rfl

theorem chart_source (i : FM) : (chartAt V i).source = univ := by
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp

theorem mem_chart_target (i : FM) {x : V} (hx : x ∈ dom) : x ∈ (chartAt V i).target := by
  have h := (chartAt V i.1).map_subtype_source (s := FOpens) ⟨i⟩ (x := ⟨x, hx⟩) (by simp)
  exact h

theorem chart_symm_val (i : FM) {x : V} (hx : x ∈ dom) : ((chartAt V i).symm x).1 = x := by
  have h := (chartAt V i.1).subtypeRestr_symm_apply (U := FOpens) ⟨i⟩ (mem_chart_target i hx)
  exact h

theorem chart_hasMFDerivAt (i p : FM) :
    HasMFDerivAt I I (chartAt V i) p (ContinuousLinearMap.id ℝ V) := by
  refine ⟨(chartAt V i).continuousAt (by simp [chart_source]), ?_⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
  apply (hasFDerivAt_id _).congr_of_eventuallyEq
  filter_upwards [isOpen_dom.mem_nhds (show (extChartAt I p p) ∈ dom from p.2)] with y hy
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, Function.comp_apply,
    modelWithCornersSelf_partialEquiv, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm, id]
  exact chart_symm_val p hy

/-- The coordinate lift of the canonical chart is the identity on the FLRW domain. -/
theorem coordinateLift_eq (i : FM) {x : V} (hx : x ∈ dom) (v : V) :
    coordinateLift (chartAt V i) x v = v := by
  have hc : chartAt V i ∈ IsManifold.maximalAtlas I ∞ FM := IsManifold.chart_mem_maximalAtlas _
  let p : FM := ⟨x, hx⟩
  have h := coordinateLift_chart_mfderiv (chartAt V i) hc (p := p) (by simp [chart_source]) v
  rwa [(chart_hasMFDerivAt i p).mfderiv] at h

theorem chart_inner_eq (i : FM) {x : V} (hx : x ∈ dom) (v w : V) :
    (flrw.chart (chartAt V i) (IsManifold.chart_mem_maximalAtlas _)).inner x v w =
      fG x v w := by
  rw [chart_inner, coordinateLift_eq i hx, coordinateLift_eq i hx]
  show fG ((chartAt V i).symm x).1 v w = fG x v w
  rw [chart_symm_val i hx]

/-! ## The embedded sphere in the canonical atlas -/

/-- Squared Euclidean norm of the spatial part. -/
def rho2 (p : V) : ℝ := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

theorem rho2_sphereCoord (s : S2) : rho2 (sphereCoord s) = 4 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
  have : rho2 (sphereCoord s) = 4 * ((s.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (s.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 + (s.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) := by
    simp [rho2, sphereCoord, R₀]; ring
  rw [this, h]; norm_num

/-- The canonical spacetime atlas of the FLRW metric. -/
abbrev KA := flrw.canonicalSpacetimeAtlas flrw_lorentz W0

/-- The sphere as an embedded spacelike surface. -/
abbrev KL := flrw.embeddedSurface flrw_lorentz W0 embed embed_isEmbedding
  embed_contMDiff embed_spacelike

/-- The orthonormalized event surface. -/
abbrev KE := KL.toEventSurface

theorem KE_param (s : S2) (y : B) : KE.param s y = sphereCoord ((KE.patch s).symm y) := rfl

theorem KE_point (s : S2) : KE.point s = sphereCoord s := rfl

theorem KE_chart_inner (s : S2) {x : V} (hx : x ∈ dom) (v w : V) :
    (KA.atlas.chart (KE.index s)).inner x v w = fG x v w :=
  chart_inner_eq _ hx v w

theorem KE_param_mem (s : S2) (y : B) : KE.param s y ∈ dom := sphereCoord_mem _

theorem KE_param_zero (s : S2) (y : B) : KE.param s y 0 = -1 := by
  rw [KE_param]; simp [sphereCoord, t₀]

theorem KE_param_rho2 (s : S2) (y : B) : rho2 (KE.param s y) = 4 := by
  rw [KE_param]; exact rho2_sphereCoord _

/-- Tangent vectors of the parametrized sphere have no time component and are
Euclidean-orthogonal to the position. -/
theorem tangent_facts (s : S2) {y : B} (hd : DifferentiableAt ℝ (KE.param s) y) (i : Fin 2) :
    patchTangent (KE.param s) y i 0 = 0 ∧
      KE.param s y 1 * patchTangent (KE.param s) y i 1 +
        KE.param s y 2 * patchTangent (KE.param s) y i 2 +
        KE.param s y 3 * patchTangent (KE.param s) y i 3 = 0 := by
  set p := KE.param s
  set D := fderiv ℝ p y
  have hp : HasFDerivAt p D y := hd.hasFDerivAt
  have hc (k : Fin 4) : HasFDerivAt (fun z => p z k)
      ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).comp D) y :=
    (ContinuousLinearMap.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp y hp
  constructor
  · have h0 : (fun z => p z 0) = fun _ => (-1 : ℝ) := funext fun z => KE_param_zero s z
    have h := hc 0
    rw [h0] at h
    have hz := h.unique (hasFDerivAt_const _ _)
    have := DFunLike.congr_fun hz (Pi.single i 1)
    simpa [patchTangent, D] using this
  · have h1 : (fun z => p z 1 ^ 2 + p z 2 ^ 2 + p z 3 ^ 2) = fun _ => (4 : ℝ) :=
      funext fun z => KE_param_rho2 s z
    have h : HasFDerivAt (fun z => p z 1 ^ 2 + p z 2 ^ 2 + p z 3 ^ 2) _ y :=
      (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
    rw [h1] at h
    have hz := h.unique (hasFDerivAt_const _ _)
    have := DFunLike.congr_fun hz (Pi.single i 1)
    simp [patchTangent, D] at this ⊢
    linarith

/-! ## The two null normal fields -/

/-- Spatial projection `(a⁰, a') ↦ (0, a')`. -/
def Psp : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun μ => if μ = 0 then (0 : V →L[ℝ] ℝ) else ContinuousLinearMap.proj μ

/-- The ambient fields `K(z) = (1, (c/2) z')`; for `c = ±1` these are the null normals. -/
def Kv (c : ℝ) (x : V) : V := e0 + (c / 2) • Psp x

@[simp] theorem Kv_zero (c : ℝ) (x : V) : Kv c x 0 = 1 := by simp [Kv, Psp, e0]
@[simp] theorem Kv_one (c : ℝ) (x : V) : Kv c x 1 = c / 2 * x 1 := by simp [Kv, Psp, e0]
@[simp] theorem Kv_two (c : ℝ) (x : V) : Kv c x 2 = c / 2 * x 2 := by simp [Kv, Psp, e0]
@[simp] theorem Kv_three (c : ℝ) (x : V) : Kv c x 3 = c / 2 * x 3 := by simp [Kv, Psp, e0]
@[simp] theorem Psp_zero (x : V) : Psp x 0 = 0 := by simp [Psp]
@[simp] theorem Psp_one (x : V) : Psp x 1 = x 1 := by simp [Psp]
@[simp] theorem Psp_two (x : V) : Psp x 2 = x 2 := by simp [Psp]
@[simp] theorem Psp_three (x : V) : Psp x 3 = x 3 := by simp [Psp]
@[simp] theorem e0_zero : e0 0 = 1 := by simp [e0]
@[simp] theorem e0_one : e0 1 = 0 := by simp [e0]
@[simp] theorem e0_two : e0 2 = 0 := by simp [e0]
@[simp] theorem e0_three : e0 3 = 0 := by simp [e0]

theorem Kv_hasFDerivAt (c : ℝ) (x : V) : HasFDerivAt (Kv c) ((c / 2) • Psp) x := by
  have h := (hasFDerivAt_const e0 x).add (((c / 2) • Psp).hasFDerivAt (x := x))
  simpa [Kv] using h

/-- The sign attached to a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-! ## Pointwise metric values on the sphere -/

theorem fG_K_K {x : V} (h0 : x 0 = -1) (hρ : rho2 x = 4) {c : ℝ} (hc : c ^ 2 = 1) :
    fG x (Kv c x) (Kv c x) = 0 := by
  have hρ' : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 4 := hρ
  rw [fG_apply, h0, sa_neg_one]
  simp only [Kv_zero, Kv_one, Kv_two, Kv_three]
  linear_combination (c ^ 2 / 4) * hρ' + hc

theorem fG_K_e0 (x : V) (c : ℝ) : fG x (Kv c x) e0 = -1 := by
  rw [fG_apply]; simp

theorem fG_Km_Kp {x : V} (h0 : x 0 = -1) (hρ : rho2 x = 4) :
    fG x (Kv (-1) x) (Kv 1 x) = -2 := by
  have hρ' : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 4 := hρ
  rw [fG_apply, h0, sa_neg_one]
  simp only [Kv_zero, Kv_one, Kv_two, Kv_three]
  linear_combination (-1 / 4 : ℝ) * hρ'

theorem fG_K_tan {x : V} (h0 : x 0 = -1) (c : ℝ) {τ : V} (hτ0 : τ 0 = 0)
    (hτ : x 1 * τ 1 + x 2 * τ 2 + x 3 * τ 3 = 0) : fG x (Kv c x) τ = 0 := by
  rw [fG_apply, h0, sa_neg_one, hτ0]
  simp only [Kv_zero, Kv_one, Kv_two, Kv_three]
  linear_combination (c / 2) * hτ

theorem fG_tan_tan {x : V} (h0 : x 0 = -1) {τ : V} (hτ0 : τ 0 = 0) :
    fG x τ τ = τ 1 ^ 2 + τ 2 ^ 2 + τ 3 ^ 2 := by
  rw [fG_apply, h0, sa_neg_one, hτ0]
  ring

theorem fG_Psp_tan {x : V} (h0 : x 0 = -1) (c : ℝ) {τ : V} (hτ0 : τ 0 = 0) :
    fG x ((c / 2) • Psp τ) τ = c / 2 * (τ 1 ^ 2 + τ 2 ^ 2 + τ 3 ^ 2) := by
  rw [fG_apply, h0, sa_neg_one, hτ0]
  simp only [Pi.smul_apply, Psp_zero, Psp_one, Psp_two, Psp_three, smul_eq_mul]
  ring

/-! ## Contracting the Christoffel symbols -/

/-- `g(Γ(τ,k), τ) = ½ k^σ ∂_σ g(τ,τ)`: the other two Christoffel terms cancel. -/
theorem inner_christoffel (g : MetricField 4) {x : V} (hx : x ∈ g.domain) (τ k : V) :
    g.inner x (fun ρ => ∑ μ, τ μ * ∑ σ, g.christoffel ρ μ σ x * k σ) τ =
      (1 / 2) * ∑ σ, k σ * ∑ μ, ∑ ν,
        partialDeriv σ (fun y => g.val y μ ν) x * τ μ * τ ν := by
  have step1 : g.inner x (fun ρ => ∑ μ, τ μ * ∑ σ, g.christoffel ρ μ σ x * k σ) τ =
      ∑ ν, ∑ μ, ∑ σ, τ ν * τ μ * k σ * ∑ ρ, g.val x ρ ν * g.christoffel ρ μ σ x := by
    unfold MetricField.inner
    simp only [Fin.sum_univ_four]
    ring
  have step2 (ν μ σ : Fin 4) :
      ∑ ρ, g.val x ρ ν * g.christoffel ρ μ σ x = g.christoffelLower ν μ σ x := by
    rw [← g.sum_val_mul_christoffel hx ν μ σ]
    exact Finset.sum_congr rfl fun ρ _ => by rw [g.symm_apply hx ρ ν]
  have hswap : ∑ ν, ∑ μ, ∑ σ, τ ν * τ μ * k σ * partialDeriv μ (fun y => g.val y σ ν) x =
      ∑ ν, ∑ μ, ∑ σ, τ ν * τ μ * k σ * partialDeriv ν (fun y => g.val y μ σ) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    rw [g.partialDeriv_val_symm hx a σ b]
    ring
  rw [step1]
  simp only [step2, MetricField.christoffelLower]
  simp only [Fin.sum_univ_four] at hswap ⊢
  linear_combination (1 / 2 : ℝ) * hswap

theorem sum_partial_eq_fderiv (g : MetricField 4) {x : V}
    (hd : ∀ μ ν, DifferentiableAt ℝ (fun y => g.val y μ ν) x) (τ k : V) :
    ∑ σ, k σ * ∑ μ, ∑ ν, partialDeriv σ (fun y => g.val y μ ν) x * τ μ * τ ν =
      fderiv ℝ (fun z => g.inner z τ τ) x k := by
  have hF : HasFDerivAt (fun z => g.inner z τ τ)
      (∑ μ, ∑ ν, (τ μ * τ ν) • fderiv ℝ (fun y => g.val y μ ν) x) x := by
    unfold MetricField.inner
    apply HasFDerivAt.fun_sum
    intro μ _
    apply HasFDerivAt.fun_sum
    intro ν _
    have h := ((hd μ ν).hasFDerivAt.mul_const (τ μ)).mul_const (τ ν)
    convert h using 1
    ext v
    simp [smul_eq_mul]
    ring
  rw [hF.fderiv]
  have hk : k = k 0 • (Pi.single 0 1 : V) + k 1 • (Pi.single 1 1 : V) +
      k 2 • (Pi.single 2 1 : V) + k 3 • (Pi.single 3 1 : V) := by
    ext i; fin_cases i <;> simp
  conv_rhs => rw [hk]
  simp only [partialDeriv, Fin.sum_univ_four, _root_.add_apply,
    _root_.smul_apply, map_add, map_smul, smul_eq_mul]
  ring

/-- Pairing the covariant derivative of a field along a patch with the tangent. -/
theorem inner_patchDerivative (g : MetricField 4) (p k : B → V) (u : B) (i : Fin 2)
    (hx : p u ∈ g.domain) (hd : ∀ μ ν, DifferentiableAt ℝ (fun y => g.val y μ ν) (p u)) :
    g.inner (p u) (patchDerivative g p k u i) (patchTangent p u i) =
      g.inner (p u) (fderiv ℝ k u (Pi.single i 1)) (patchTangent p u i) +
        (1 / 2) * fderiv ℝ (fun z => g.inner z (patchTangent p u i) (patchTangent p u i))
          (p u) (k u) := by
  have he : g.inner (p u) (patchDerivative g p k u i) (patchTangent p u i) =
      g.inner (p u) (fderiv ℝ k u (Pi.single i 1)) (patchTangent p u i) +
      g.inner (p u)
        (fun ρ => ∑ μ, patchTangent p u i μ * ∑ σ, g.christoffel ρ μ σ (p u) * k u σ)
        (patchTangent p u i) :=
    g.inner_add_left _ _ _ _
  rw [he, inner_christoffel g hx, sum_partial_eq_fderiv g hd]

/-! ## Derivative of the metric along the null normal -/

/-- `t ↦ a(−1 + t)` has derivative `ȧ(−1) = −2/3` at `0`. -/
theorem sa_shift_hasDerivAt : HasDerivAt (fun t : ℝ => sa (-1 + t)) (-(2 / 3)) 0 := by
  have h : HasDerivAt sa (-(2 / 3)) (-1 + 0) := by
    have := sa_hasDerivAt (t := -1) (by norm_num)
    simpa using this
  have hl : HasDerivAt (fun t : ℝ => -1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (-1)
  have := h.comp (0 : ℝ) hl
  rw [mul_one] at this
  exact this

/-- Along the line `x + t K`, the quantity `g(τ,τ) = a(t)²|τ|²` changes at the rate
`2 a ȧ |τ|² = −(4/3)|τ|²`. -/
theorem line_hasDerivAt {x τ : V} (h0 : x 0 = -1) (hτ0 : τ 0 = 0) (c : ℝ) :
    HasDerivAt (fun t : ℝ => fG (x + t • Kv c x) τ τ)
      ((-4 / 3) * (τ 1 ^ 2 + τ 2 ^ 2 + τ 3 ^ 2)) 0 := by
  set n := τ 1 ^ 2 + τ 2 ^ 2 + τ 3 ^ 2
  have hfun : (fun t : ℝ => fG (x + t • Kv c x) τ τ) = fun t => sa (-1 + t) ^ 2 * n := by
    funext t
    have hz0 : (x + t • Kv c x) 0 = -1 + t := by simp [h0]
    rw [fG_apply, hz0, hτ0]
    ring
  rw [hfun]
  have hfin := (sa_shift_hasDerivAt.pow 2).mul_const n
  convert hfin using 1
  simp [sa_neg_one]
  ring

/-! ## The expansion of the sphere along the null normals -/

section Surface

variable (s : S2)

theorem KE_mem_target : KE.patch s s ∈ (KE.patch s).target :=
  (KE.patch s).map_source (KE.centre s)

theorem KE_param_diff {y : B} (hy : y ∈ (KE.patch s).target) :
    DifferentiableAt ℝ (KE.param s) y :=
  ((KE.regular s).contDiffAt ((KE.patch s).open_target.mem_nhds hy)).differentiableAt
    (by norm_num)

theorem KE_param_centre : KE.param s (KE.patch s s) = sphereCoord s :=
  KE.param_apply (KE.centre s)

theorem chart_domain_mem {x : V} (hx : x ∈ dom) : x ∈ (KA.atlas.chart (KE.index s)).domain :=
  mem_chart_target _ hx

theorem chart_val_diff {x : V} (hx : x ∈ dom) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y => (KA.atlas.chart (KE.index s)).val y μ ν) x :=
  differentiableAt_of_contDiffOn (KA.atlas.chart (KE.index s)).isOpen_domain
    (chart_domain_mem s hx) (by norm_num) (KA.atlas.smooth_chart (KE.index s) μ ν)

theorem inner_differentiableAt (g : MetricField 4) {x : V}
    (hd : ∀ μ ν, DifferentiableAt ℝ (fun y => g.val y μ ν) x) (τ : V) :
    DifferentiableAt ℝ (fun z => g.inner z τ τ) x := by
  unfold MetricField.inner
  exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
    ((hd μ ν).mul_const _).mul_const _

/-- The ambient normal field restricted to the patch is normal at every point. -/
theorem KE_K_normal (c : ℝ) {y : B} (hy : y ∈ (KE.patch s).target) (i : Fin 2) :
    (KA.atlas.chart (KE.index s)).inner (KE.param s y) (Kv c (KE.param s y))
      (patchTangent (KE.param s) y i) = 0 := by
  obtain ⟨h0, h1⟩ := tangent_facts s (KE_param_diff s hy) i
  rw [KE_chart_inner s (KE_param_mem s y)]
  exact fG_K_tan (KE_param_zero s y) c h0 h1

/-- Every term of the trace is `c/2 + ȧ(−1) = c/2 − 2/3`. -/
theorem KE_term (c : ℝ) (i : Fin 2) :
    let g := KA.atlas.chart (KE.index s)
    let p := KE.param s
    let u := KE.patch s s
    g.inner (p u) (patchDerivative g p (Kv c ∘ p) u i) (patchTangent p u i) =
      c / 2 - 2 / 3 := by
  intro g p u
  have hu := KE_mem_target s
  have hpd := KE_param_diff s hu
  have hxd : p u ∈ dom := KE_param_mem s u
  have hx0 : p u 0 = -1 := KE_param_zero s u
  set x := p u with hxdef
  set τ := patchTangent p u i with hτdef
  have hτ0 : τ 0 = 0 := (tangent_facts s hpd i).1
  have hd := chart_val_diff s hxd
  rw [inner_patchDerivative g p (Kv c ∘ p) u i (chart_domain_mem s hxd) hd]
  -- first term
  have hk : HasFDerivAt (Kv c ∘ p) (((c / 2) • Psp).comp (fderiv ℝ p u)) u :=
    (Kv_hasFDerivAt c (p u)).comp u hpd.hasFDerivAt
  rw [hk.fderiv]
  have hA : g.inner x ((((c / 2) • Psp).comp (fderiv ℝ p u)) (Pi.single i 1)) τ =
      c / 2 * (τ 1 ^ 2 + τ 2 ^ 2 + τ 3 ^ 2) := by
    rw [KE_chart_inner s hxd]
    have : (((c / 2) • Psp).comp (fderiv ℝ p u)) (Pi.single i 1) = (c / 2) • Psp τ := rfl
    rw [this, fG_Psp_tan hx0 c hτ0]
  rw [hA]
  -- second term
  have heq : (fun z => g.inner z τ τ) =ᶠ[𝓝 x] fun z => fG z τ τ := by
    filter_upwards [isOpen_dom.mem_nhds hxd] with z hz
    exact KE_chart_inner s hz τ τ
  have hdiff : DifferentiableAt ℝ (fun z => fG z τ τ) x :=
    (inner_differentiableAt g hd τ).congr_of_eventuallyEq heq.symm
  rw [heq.fderiv_eq]
  have hline : HasDerivAt (fun t : ℝ => fG (x + t • Kv c x) τ τ)
      (fderiv ℝ (fun z => fG z τ τ) x (Kv c x)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • Kv c x) (Kv c x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • Kv c x) ((1 : ℝ) • Kv c x) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (Kv c x)
      rw [one_smul] at h1
      exact h1.const_add x
    have hx' : x + (0 : ℝ) • Kv c x = x := by simp
    have hd' : HasFDerivAt (fun z => fG z τ τ) (fderiv ℝ (fun z => fG z τ τ) x)
        (x + (0 : ℝ) • Kv c x) := by
      rw [hx']; exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hl
  have hval := hline.unique (line_hasDerivAt hx0 hτ0 c)
  have hkx : (Kv c ∘ p) u = Kv c x := rfl
  rw [hkx, hval]
  -- normalization of τ
  have hn : τ 1 ^ 2 + τ 2 ^ 2 + τ 3 ^ 2 = 1 := by
    have h := KE.param_ortho s i i
    simp only at h
    change g.inner x τ τ = 1 at h
    rw [KE_chart_inner s hxd, fG_tan_tan hx0 hτ0] at h
    exact h
  rw [hn]
  ring

/-- The expansion of the sphere along `K = (1, (c/2) x)` is `c − 4/3`. -/
theorem KE_expansion (c : ℝ) :
    KE.expansionIn s (Kv c (KE.point s)) = c - 4 / 3 := by
  have hu := KE_mem_target s
  have hN : ∀ᶠ y in 𝓝 (KE.patch s s), ∀ i, (KA.atlas.chart (KE.index s)).inner
      (KE.param s y) ((Kv c ∘ KE.param s) y) (patchTangent (KE.param s) y i) = 0 := by
    filter_upwards [(KE.patch s).open_target.mem_nhds hu] with y hy i
    exact KE_K_normal s c hy i
  have hk : DifferentiableAt ℝ (Kv c ∘ KE.param s) (KE.patch s s) :=
    ((Kv_hasFDerivAt c _).comp _ (KE_param_diff s hu).hasFDerivAt).differentiableAt
  have hP := KE.patchExpansion_eq_neg_inner_meanCurvatureVector s hk hN
  have hpu : KE.param s (KE.patch s s) = KE.point s := KE_param_centre s
  have hN' : ∀ i, (KA.atlas.chart (KE.index s)).inner (KE.point s) (Kv c (KE.point s))
      (KE.tangent s s i) = 0 := by
    intro i
    have h := KE_K_normal s c hu i
    rw [hpu] at h
    exact h
  rw [KE.expansionIn_eq_neg_inner_meanCurvatureVector s _ hN']
  have hku : (Kv c ∘ KE.param s) (KE.patch s s) = Kv c (KE.point s) := by
    rw [Function.comp_apply, hpu]
  rw [hku] at hP
  rw [← hP, patchExpansion_eq_trace _ _ _ (KE.param_ortho s), Fin.sum_univ_two]
  have h0 := KE_term s c 0
  have h1 := KE_term s c 1
  simp only at h0 h1
  rw [h0, h1]
  ring

theorem KE_trapped : KE.Trapped := by
  have hx (s : S2) : KE.point s ∈ dom := sphereCoord_mem s
  have h0 (s : S2) : KE.point s 0 = -1 := by rw [KE_point]; simp [sphereCoord, t₀]
  have hρ (s : S2) : rho2 (KE.point s) = 4 := rho2_sphereCoord s
  rw [KE.trapped_iff_two_null_expansions (fun s b => Kv (sgn b) (KE.point s))]
  · intro s b
    rw [KE_expansion]
    cases b <;> simp [sgn] <;> norm_num
  · intro s b
    show (KA.atlas.chart (KE.index s)).inner _ _ _ = 0
    rw [KE_chart_inner s (hx s)]
    exact fG_K_K (h0 s) (hρ s) (sgn_sq b)
  · intro s b
    have h := flrw.embeddedVector_future flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike s (Kv (sgn b) (KE.point s))
    simp only at h
    refine h.mpr ?_
    show fG (sphereCoord s) (coordinateLift (chartAt V (KL.index s)) (sphereCoord s)
      (Kv (sgn b) (sphereCoord s))) e0 < 0
    rw [coordinateLift_eq _ (sphereCoord_mem s), fG_K_e0]
    norm_num
  · intro s b i
    have h := KE_K_normal s (sgn b) (KE_mem_target s) i
    rw [KE_param_centre s] at h
    exact h
  · intro s
    show (KA.atlas.chart (KE.index s)).inner _ _ _ ≠ 0
    rw [KE_chart_inner s (hx s)]
    have hf : sgn false = -1 := rfl
    have ht : sgn true = 1 := rfl
    rw [hf, ht, fG_Km_Kp (h0 s) (hρ s)]
    norm_num

end Surface

end TrappedAux

open PseudoRiemannian.Penrose.C4Metric TrappedAux in
/-- **The trapped sphere.** Both future null expansions of the coordinate sphere
`t = −1`, `|x| = 2` of contracting dust FLRW are negative (`−1/3` and `−7/3`). -/
theorem flrw_trapped :
    flrw.NegativeNormalizedExpansions flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  (flrw.normalizedExpansions_iff_trapped flrw_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike).mpr KE_trapped

end PseudoRiemannian.Penrose.FLRWWitness

end
