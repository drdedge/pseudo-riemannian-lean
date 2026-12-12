import PseudoRiemannian.Basic.Atlas

/-!
# Curvature blow-up obstructs `C²` endpoint extensions

This file isolates the purely local part of the classical argument that an unbounded scalar
curvature invariant along a curve is an obstruction to extending the metric, as a `C²`
Lorentzian (or any signature) metric, through the endpoint of that curve.

## The notion of extension

Everything in this library is chart-based, so the extension notion is formulated with charts.
A `C2EndpointExtension g γ l` consists of

* a second coordinate-chart metric `target` which is `C²` on its open domain,
* a `ChartTransition g target`, i.e. a `C³` map `Φ` with invertible Jacobian, defined on an open
  `overlap ⊆ g.domain`, satisfying `g = Φ^* target` on `overlap`,
* the eventual membership of `γ` in `overlap` along the filter `l`, and
* a point `p` of `target.domain` with `Φ (γ s) → p` along `l`.

This is the coordinate expression of the standard notion: if `(M, g)` embeds isometrically in a
spacetime `(M', g')` with `C²` metric, and the image of the curve has an endpoint `p ∈ M'`, then a
chart of `M'` around `p` and the embedding provide exactly such data near the end of the curve.
The step "manifold extension ⇒ chart data" is a prose remark and is *not* formalised here: there
is no manifold-level extension theory in this library.

## What is proved

* `ScalarInvariant`: a scalar built from the metric which is transported by chart transitions
  into `C²` charts and continuous on `C²` charts.
* `ScalarInvariant.tendsto_of_extension`: along any curve admitting a `C²` endpoint extension,
  every such invariant converges (to its value at the endpoint in the extension).
* `ScalarInvariant.isEmpty_extension_of_tendsto_abs_atTop`,
  `ScalarInvariant.isEmpty_extension_of_not_isBoundedUnder`: blow-up or unboundedness of the
  invariant along the curve rules out every `C²` endpoint extension.
* `kretschmannInvariant`, `scalarCurvatureInvariant`: the Kretschmann scalar and the scalar
  curvature are instances.

Nothing here mentions geodesics or affine parameters: the obstruction only uses the convergence of
the curve in the putative extension. The geodesic and finite-affine-parameter input enters when the
lemma is applied (see `PseudoRiemannian.Solutions.KerrGeodesics`).
-/

namespace PseudoRiemannian

open Filter Topology

variable {n : ℕ}

/-! ### Continuity of curvature scalars for `C²` metrics -/

namespace MetricField

variable (g : MetricField n)

/-- Under `C²` regularity, the fully covariant Riemann tensor is continuous on the domain. -/
theorem continuousOn_riemannLower (hg : g.IsSmooth 2) (α β μ ν : Fin n) :
    ContinuousOn (g.riemannLower α β μ ν) g.domain := by
  have hg' : g.IsSmooth (0 + 2) := by rwa [zero_add]
  exact (g.contDiffOn_riemannLower (k := 0) hg' α β μ ν).continuousOn

/-- Under `C²` regularity, the mixed Riemann tensor is continuous on the domain. -/
theorem continuousOn_riemann (hg : g.IsSmooth 2) (ρ σ μ ν : Fin n) :
    ContinuousOn (g.riemann ρ σ μ ν) g.domain := by
  have hg' : g.IsSmooth (0 + 2) := by rwa [zero_add]
  exact (g.contDiffOn_riemann (k := 0) hg' ρ σ μ ν).continuousOn

/-- For a `C²` metric, inverse-metric entries are continuous on the domain. -/
theorem continuousOn_inv (hg : g.IsSmooth 2) (μ ν : Fin n) :
    ContinuousOn (fun x => g.inv x μ ν) g.domain :=
  (g.contDiffOn_inv (k := 2) hg μ ν).continuousOn

/-- Under `C²` regularity, the contravariant Riemann tensor is continuous on the domain. -/
theorem continuousOn_riemannUpper (hg : g.IsSmooth 2) (α β μ ν : Fin n) :
    ContinuousOn (g.riemannUpper α β μ ν) g.domain := by
  have hI := g.continuousOn_inv hg
  have hR := g.continuousOn_riemannLower hg
  unfold riemannUpper
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
    continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ => ?_
  exact ((((hI α a).mul (hI β b)).mul (hI μ c)).mul (hI ν d)).mul (hR a b c d)

/-- Under `C²` regularity, the Kretschmann scalar is continuous on the domain. -/
theorem continuousOn_kretschmann (hg : g.IsSmooth 2) :
    ContinuousOn g.kretschmann g.domain := by
  have hU := g.continuousOn_riemannUpper hg
  have hR := g.continuousOn_riemannLower hg
  unfold kretschmann
  exact continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun β _ =>
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      (hU α β μ ν).mul (hR α β μ ν)

/-- Under `C²` regularity, the Ricci tensor is continuous on the domain. -/
theorem continuousOn_ricci (hg : g.IsSmooth 2) (μ ν : Fin n) :
    ContinuousOn (g.ricci μ ν) g.domain := by
  have hR := g.continuousOn_riemann hg
  unfold ricci
  exact continuousOn_finsetSum _ fun ρ _ => hR ρ μ ρ ν

/-- Under `C²` regularity, the scalar curvature is continuous on the domain. -/
theorem continuousOn_scalarCurvature (hg : g.IsSmooth 2) :
    ContinuousOn g.scalarCurvature g.domain := by
  have hI := g.continuousOn_inv hg
  have hR := g.continuousOn_ricci hg
  unfold scalarCurvature
  exact continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
    (hI μ ν).mul (hR μ ν)

end MetricField

/-! ### Endpoint extensions -/

/-- A `C²` endpoint extension of the chart metric `g` along the curve `γ`, as the parameter tends
along the filter `l`. See the module docstring for how this encodes the usual manifold notion. -/
structure C2EndpointExtension {ι : Type*} (g : MetricField n) (γ : ι → Fin n → ℝ)
    (l : Filter ι) where
  /-- The chart metric of the extension near the endpoint. -/
  target : MetricField n
  /-- The extension metric is `C²` on its domain. -/
  target_smooth : target.IsSmooth 2
  /-- An isometric `C³` coordinate change from part of `g.domain` into the extension chart. -/
  chart : ChartTransition g target
  /-- The tail of the curve lies in the overlap where the isometry is defined. -/
  eventually_mem : ∀ᶠ s in l, γ s ∈ chart.overlap
  /-- The endpoint of the curve in the extension. -/
  endpoint : Fin n → ℝ
  /-- The endpoint is an interior point of the extension chart. -/
  endpoint_mem : endpoint ∈ target.domain
  /-- The image of the curve converges to the endpoint. -/
  tendsto_endpoint : Tendsto (fun s => chart.toFun (γ s)) l (𝓝 endpoint)

/-- A scalar curvature invariant: a scalar assigned to every chart metric, transported by chart
transitions into `C²` charts and continuous on `C²` charts. Locality is implicit in the
transport axiom (an inclusion of open sets is a chart transition). -/
structure ScalarInvariant (n : ℕ) where
  /-- The value of the invariant of the chart metric `g` at the coordinate point `x`. -/
  eval : MetricField n → (Fin n → ℝ) → ℝ
  /-- Invariance under isometric `C³` changes of chart into a `C²` chart. -/
  transport : ∀ {g₁ g₂ : MetricField n} (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ},
    x ∈ τ.overlap → g₂.IsSmooth 2 → eval g₁ x = eval g₂ (τ.toFun x)
  /-- Continuity on the domain of a `C²` chart metric. -/
  continuousOn : ∀ {g : MetricField n}, g.IsSmooth 2 → ContinuousOn (eval g) g.domain

namespace ScalarInvariant

variable (I : ScalarInvariant n)

/-- **Convergence along extendible curves.** If `γ` has a `C²` endpoint extension along `l`,
every scalar curvature invariant of `g` converges along `γ`, to its value at the endpoint. -/
theorem tendsto_of_extension {ι : Type*} {g : MetricField n} {γ : ι → Fin n → ℝ}
    {l : Filter ι} (E : C2EndpointExtension g γ l) :
    Tendsto (fun s => I.eval g (γ s)) l (𝓝 (I.eval E.target E.endpoint)) := by
  have hcont : ContinuousAt (I.eval E.target) E.endpoint :=
    (I.continuousOn E.target_smooth).continuousAt
      (E.target.isOpen_domain.mem_nhds E.endpoint_mem)
  refine (hcont.tendsto.comp E.tendsto_endpoint).congr' ?_
  filter_upwards [E.eventually_mem] with s hs
  exact (I.transport E.chart hs E.target_smooth).symm

/-- Along a curve with a `C²` endpoint extension every scalar invariant is eventually bounded. -/
theorem isBoundedUnder_of_extension {ι : Type*} {g : MetricField n} {γ : ι → Fin n → ℝ}
    {l : Filter ι} (E : C2EndpointExtension g γ l) :
    IsBoundedUnder (· ≤ ·) l (fun s => |I.eval g (γ s)|) :=
  ((I.tendsto_of_extension E).abs).isBoundedUnder_le

/-- **Inextendibility lemma (unbounded form).** If a scalar curvature invariant is not eventually
bounded along `γ`, then `γ` has no `C²` endpoint extension along `l`. -/
theorem isEmpty_extension_of_not_isBoundedUnder {ι : Type*} {g : MetricField n}
    {γ : ι → Fin n → ℝ} {l : Filter ι}
    (h : ¬ IsBoundedUnder (· ≤ ·) l (fun s => |I.eval g (γ s)|)) :
    IsEmpty (C2EndpointExtension g γ l) :=
  ⟨fun E => h (I.isBoundedUnder_of_extension E)⟩

/-- **Inextendibility lemma (blow-up form).** If `|I|` tends to `+∞` along `γ` (for a non-trivial
filter `l`), then `γ` has no `C²` endpoint extension along `l`. -/
theorem isEmpty_extension_of_tendsto_abs_atTop {ι : Type*} {g : MetricField n}
    {γ : ι → Fin n → ℝ} {l : Filter ι} [l.NeBot]
    (h : Tendsto (fun s => |I.eval g (γ s)|) l atTop) :
    IsEmpty (C2EndpointExtension g γ l) :=
  I.isEmpty_extension_of_not_isBoundedUnder (not_isBoundedUnder_of_tendsto_atTop h)

/-- **Inextendibility lemma (signed blow-up form).** -/
theorem isEmpty_extension_of_tendsto_atTop {ι : Type*} {g : MetricField n}
    {γ : ι → Fin n → ℝ} {l : Filter ι} [l.NeBot]
    (h : Tendsto (fun s => I.eval g (γ s)) l atTop) :
    IsEmpty (C2EndpointExtension g γ l) :=
  I.isEmpty_extension_of_tendsto_abs_atTop
    (tendsto_abs_atTop_atTop.comp h)

end ScalarInvariant

/-- The Kretschmann scalar `R^{αβμν} R_{αβμν}` as a scalar curvature invariant. -/
noncomputable def kretschmannInvariant (n : ℕ) : ScalarInvariant n where
  eval g := g.kretschmann
  transport τ _ hx hg₂ := τ.kretschmann_eq hx hg₂
  continuousOn hg := MetricField.continuousOn_kretschmann _ hg

/-- The scalar curvature as a scalar curvature invariant. -/
noncomputable def scalarCurvatureInvariant (n : ℕ) : ScalarInvariant n where
  eval g := g.scalarCurvature
  transport τ _ hx hg₂ := τ.scalarCurvature_eq hx hg₂
  continuousOn hg := MetricField.continuousOn_scalarCurvature _ hg

/-- **Kretschmann form of the inextendibility lemma.** If the Kretschmann scalar tends to `+∞`
along `γ`, no `C²` endpoint extension of the metric along `γ` exists. -/
theorem isEmpty_C2EndpointExtension_of_kretschmann_tendsto_atTop {ι : Type*}
    {g : MetricField n} {γ : ι → Fin n → ℝ} {l : Filter ι} [l.NeBot]
    (h : Tendsto (fun s => g.kretschmann (γ s)) l atTop) :
    IsEmpty (C2EndpointExtension g γ l) :=
  (kretschmannInvariant n).isEmpty_extension_of_tendsto_atTop h

end PseudoRiemannian
