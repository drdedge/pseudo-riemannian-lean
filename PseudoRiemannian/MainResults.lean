import PseudoRiemannian.Basic.PartialDeriv
import PseudoRiemannian.Basic.RicciEinstein
import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.Frame.Cartan
import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Solutions.Schwarzschild
import PseudoRiemannian.Solutions.Kerr
import PseudoRiemannian.Solutions.ReissnerNordstrom
import PseudoRiemannian.Solutions.DeSitter
import PseudoRiemannian.Solutions.BianchiKasner
import PseudoRiemannian.Solutions.PPWave
import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Hypersurface.GaussCodazzi
import PseudoRiemannian.Hypersurface.ADMCurvature
import PseudoRiemannian.Integral.AtlasIntegral
import PseudoRiemannian.Integral.ChernGaussBonnet.BoxIdentity
import PseudoRiemannian.Integral.ChernGaussBonnet.PfaffianIdentity
import PseudoRiemannian.Matter.EnergyConditions

/-!
# Main results: a reviewer's index

This file indexes selected coordinate, curvature and focusing results. Each `main_<name>` theorem
repeats the statement of an existing theorem verbatim and is proved by that theorem, so a reader
can check *what* is proved here without opening the module where it is proved. Every `main_`
theorem has a `#print axioms` line in `PseudoRiemannian/Test/Audit.lean`.

## Scope (read this first)

A `MetricField n` is a symmetric, non-degenerate matrix-valued function on an open set
`domain ⊆ ℝⁿ`. Curvature is computed from coordinate partial derivatives on that set.
The focusing results indexed here concern a given congruence on a given chart.

For the global Penrose theorem, import `PseudoRiemannian.Penrose` and see
`PseudoRiemannian.Penrose.C4Metric.penrose_not_complete_direct` and
`penrose_not_complete_optical` in `Matter/EnergyConditions/ClassicalCompleteness.lean`.
On a smooth four-manifold with a C⁴ time-oriented Lorentzian metric, the hypotheses
include a noncompact Cauchy set, null convergence and a compact C³ trapped surface.
The two focusing estimates share the global proof. See `docs/PENROSE_EQUIVALENCE.md`
for the precise statement and the quantitative affine bound. `Examples/KruskalWitness.lean`
applies both comparisons to the trapped sphere in the Kruskal model of Schwarzschild.
Smooth orthogonal splitting and the Hawking and Hawking-Penrose singularity theorems
remain research goals.

## Trusted definitions

A statement is only as meaningful as the definitions it uses. The ones a reviewer should check
are listed below with the file that defines them.

* Coordinates and calculus
  * `PseudoRiemannian.partialDeriv` (`Basic/PartialDeriv.lean`): `∂_μ f x` defined through
    Mathlib's `fderiv` applied to the basis vector `Pi.single μ 1`.
* Metric and curvature (`Basic/MetricField.lean`, `Basic/Christoffel.lean`,
  `Basic/Riemann.lean`, `Basic/CurvatureDefs.lean`)
  * `MetricField n`: `domain` (open), `val`, `symm`, `det_ne_zero`; inverse `MetricField.inv`.
  * `MetricField.IsSmooth k`: every component is `ContDiffOn ℝ k` on the domain.
  * `MetricField.christoffel`: `Γ^ρ_{μν} = g^{ρσ} Γ_{σμν}` with `Γ_{σμν}` given by
    `MetricField.christoffelLower` (the first-kind symbols built from `partialDeriv` of `val`).
  * `MetricField.riemann`: `R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ}Γ^λ_{νσ} -
    Γ^ρ_{νλ}Γ^λ_{μσ}` (MTW / Wald sign convention).
  * `MetricField.ricci` (`R_{σν} = R^ρ_{σρν}`), `scalarCurvature`, `einstein`
    (`G_{μν} = R_{μν} - ½ R g_{μν}`), `kretschmann`.
* Frames (`Frame/Coframe.lean`, `Frame/Cartan.lean`)
  * `OrthonormalCoframe n g s`: a coframe `e^a_μ` with `g = eᵀ η e`, where
    `η = diag(s, 1, …, 1)` (`sigDiag`); `s = -1` is Lorentzian with signature `(-,+,+,+)`.
  * `OrthonormalCoframe.connForm`, `curvForm`.
* Coordinate changes (`Basic/Atlas.lean`)
  * `ChartTransition g₁ g₂`: a `C³` map `Φ` with non-vanishing Jacobian determinant on an open
    overlap `⊆ g₁.domain`, mapping into `g₂.domain`, with `g₁ = Jᵀ (g₂ ∘ Φ) J` there;
    `MetricAtlas` (a family of `C²` charts with pairwise transitions).
* Matter and causal notions (`Matter/EnergyConditions/Basic.lean`, `Hypersurface/`,
  `Matter/EnergyConditions/Singularity.lean`)
  * `MetricField.SatisfiesSEC`, `SatisfiesNEC` (pointwise, quantified over causal / null
    vectors), `congruenceExpansion`, `nullExpansion`, `IsTrappedNullPair`,
    `IsFutureCompleteCongruence`.
* Spacetimes (`Solutions/`)
  * `schwarzschild M` on `schwarzschildDomain M` (`r > 0`, `1 - 2M/r ≠ 0`, `sin θ ≠ 0`),
    `kerrMetric M a`, `reissnerNordstrom M Q`, `deSitter H`, `kasner p₁ p₂ p₃`,
    `planeWave A`, `flrw a k ha`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix
open MeasureTheory

/-! ## Calculus and curvature identities -/

/-- Symmetry of second partial derivatives (Schwarz/Clairaut) for `C²` functions on an open set. -/
theorem main_partialDeriv_comm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (μ ν : Fin n) (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x :=
  partialDeriv_comm μ ν hU hx hf

/-- The contracted Bianchi identity `∇^μ G_{μν} = 0` for a `C³` metric of any signature and
dimension. -/
theorem main_contracted_bianchi {n : ℕ} (g : MetricField n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 3) (ν : Fin n) :
    g.divTensor02 (fun y a b => g.einstein a b y) ν x = 0 :=
  g.contracted_bianchi hx hg ν

/-- Uniqueness of the Cartan connection 1-form: any `η`-antisymmetric `ω` solving the first
structure equation equals the Levi-Civita connection form of the coframe. -/
theorem main_connForm_unique {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 1)
    (omega : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hcompat : ∀ a b μ : Fin (n + 1),
      sigDiag n s a * omega a b μ + sigDiag n s b * omega b a μ = 0)
    (hcartan : ∀ a μ ν : Fin (n + 1),
      partialDeriv μ (fun y => e.coframe y a ν) x -
        partialDeriv ν (fun y => e.coframe y a μ) x +
        ∑ b : Fin (n + 1), (omega a b μ * e.coframe x b ν - omega a b ν * e.coframe x b μ) = 0) :
    ∀ a b μ : Fin (n + 1), omega a b μ = e.connForm a b μ x :=
  e.connForm_unique hx he omega hcompat hcartan

/-- The frame route and the coordinate route agree: the Cartan curvature 2-form is the
coordinate Riemann tensor expressed in the frame. -/
theorem main_curvForm_eq_riemann {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (a b μ ν : Fin (n + 1)) :
    e.curvForm a b μ ν x =
      ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        e.coframe x a ρ * g.riemann ρ σ μ ν x * e.frame x σ b :=
  e.curvForm_eq_riemann hx he a b μ ν

/-! ## Coordinate invariance -/

/-- The Einstein field equations (with cosmological constant) hold in one chart iff they hold in
the other, when the stress tensor transforms as a `(0,2)` tensor. -/
theorem main_einstein_field_eq_iff {n : ℕ} {g₁ g₂ : MetricField n} (τ : ChartTransition g₁ g₂)
    {x : Fin n → ℝ} (hx : x ∈ τ.overlap) (hg₂ : g₂.IsSmooth 2) (Λ κ : ℝ)
    (T₁ T₂ : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hT : ∀ μ ν : Fin n, T₁ μ ν x =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian τ.toFun x α μ * jacobian τ.toFun x β ν * T₂ α β (τ.toFun x)) :
    (∀ μ ν : Fin n, g₁.einstein μ ν x + Λ * g₁.val x μ ν = κ ^ 2 * T₁ μ ν x) ↔
      (∀ α β : Fin n,
        g₂.einstein α β (τ.toFun x) + Λ * g₂.val (τ.toFun x) α β =
          κ ^ 2 * T₂ α β (τ.toFun x)) :=
  τ.einstein_field_eq_iff hx hg₂ Λ κ T₁ T₂ hT

/-- The Kretschmann scalar is a well-defined function on an atlas. -/
theorem main_kretschmann_wellDefined {ι : Type*} {n : ℕ} (A : MetricAtlas ι n) (i j : ι)
    {x : Fin n → ℝ} (hx : x ∈ (A.transition i j).overlap) :
    (A.chart i).kretschmann x =
      (A.chart j).kretschmann ((A.transition i j).toFun x) :=
  A.kretschmann_wellDefined i j hx

/-- Change of variables for the Riemannian/Lorentzian volume density across a chart transition. -/
theorem main_integral_volDensity_eq {n : ℕ} {g₁ g₂ : MetricField n} (τ : ChartTransition g₁ g₂)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (hSsub : S ⊆ τ.overlap)
    (hinj : Set.InjOn τ.toFun S)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) (hf : ∀ x ∈ S, f₁ x = f₂ (τ.toFun x)) :
    (∫ x in S, g₁.volDensity x * f₁ x) =
      ∫ y in τ.toFun '' S, g₂.volDensity y * f₂ y :=
  τ.integral_volDensity_eq hS hSsub hinj f₁ f₂ hf

/-! ## Exact solutions (each on its stated chart domain) -/

/-- Schwarzschild solves the vacuum Einstein equations on its chart domain. -/
theorem main_schwarzschild_vacuum {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M)
    (μ ν : Fin 4) :
    (schwarzschild M).einstein μ ν x = 0 :=
  schwarzschild_einstein_zero hx μ ν

/-- The Schwarzschild Kretschmann scalar is `48 M² / r⁶`. -/
theorem main_schwarzschild_kretschmann {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 :=
  schwarzschild_kretschmann hx

/-- Kerr (Boyer–Lindquist) solves the vacuum Einstein equations on its chart domain. -/
theorem main_kerr_vacuum (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (μ ν : Fin 4) :
    (kerrMetric M a).einstein μ ν x = 0 :=
  kerr_einstein_zero M a hx μ ν

/-- The Kerr Kretschmann scalar in Boyer–Lindquist coordinates. -/
theorem main_kerr_kretschmann (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).kretschmann x =
      48 * M ^ 2 *
        ((x 1) ^ 6 - 15 * (x 1) ^ 4 * a ^ 2 * Real.cos (x 2) ^ 2 +
          15 * (x 1) ^ 2 * a ^ 4 * Real.cos (x 2) ^ 4 - a ^ 6 * Real.cos (x 2) ^ 6) /
        (kerrSigma a (x 1) (x 2)) ^ 6 :=
  kerr_kretschmann M a hx

/-- Reissner–Nordström has vanishing scalar curvature, so its Einstein tensor equals its Ricci
tensor (the trace-free Maxwell source). -/
theorem main_reissnerNordstrom_einstein {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnDomain M Q)
    (μ ν : Fin 4) :
    (reissnerNordstrom M Q).einstein μ ν x = (reissnerNordstrom M Q).ricci μ ν x :=
  rn_einstein hx μ ν

/-- Flat-slicing de Sitter solves `G_{μν} + Λ g_{μν} = 0` with `Λ = 3H²`. -/
theorem main_deSitter_einstein (H : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (deSitter H).einstein μ ν x + 3 * H ^ 2 * (deSitter H).val x μ ν = 0 :=
  deSitter_einstein H μ ν x

/-- Kasner is a vacuum solution when `∑ pᵢ = ∑ pᵢ² = 1`. -/
theorem main_kasner_vacuum {p₁ p₂ p₃ : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ kasnerDomain) (μ ν : Fin 4) :
    (kasner p₁ p₂ p₃).einstein μ ν x = 0 :=
  kasner_einstein_zero h1 h2 hx μ ν

/-- A plane wave with nonzero profile is genuinely curved (a non-vacuity check on the pp-wave
family). -/
theorem main_planeWave_riemann_nonzero {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) {p : Fin 4 → ℝ}
    (hAp : A (p 0) ≠ 0) :
    (planeWave A).riemann 1 2 0 2 p ≠ 0 :=
  planeWave_riemann_nonzero hA hAp

/-- FLRW with a perfect-fluid source: the Einstein equations are equivalent to the two
Friedmann equations. -/
theorem main_flrw_friedmann {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) (ρ p Λ κ : ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ)
    (hTii : ∀ i : Fin 4, i ≠ 0 → T i i = p * (flrw a k ha).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw a k ha).einstein μ ν x + Λ * (flrw a k ha).val x μ ν = κ ^ 2 * T μ ν) ↔
    (3 * (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2 - Λ = κ ^ 2 * ρ ∧
     -(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ =
       κ ^ 2 * p) :=
  flrw_friedmann_kappa_iff ha hx ρ p Λ κ T hT00 hTii hToff

/-! ## Hypersurfaces -/

/-- The Gauss equation in Gaussian normal coordinates. -/
theorem main_gauss_equation {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    gn.toMetricField.riemannLower i.succ j.succ k.succ l.succ x =
      (gn.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) +
        s * (gn.extCurv i l x * gn.extCurv j k x -
             gn.extCurv i k x * gn.extCurv j l x) :=
  gn.gauss_equation hx hg i j k l

/-- The Codazzi equation in Gaussian normal coordinates. -/
theorem main_codazzi_equation {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k : Fin m) :
    gn.toMetricField.riemannLower 0 i.succ j.succ k.succ x =
      (gn.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
      (gn.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x) :=
  gn.codazzi_equation hx hg i j k

/-- The ADM Hamiltonian constraint for a general lapse and shift. -/
theorem main_adm_hamiltonian_constraint {m : ℕ} {s : ℝ} (adm : ADMMetric m s)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (hg : adm.toMetricField.IsSmooth 2) :
    2 * ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.einstein μ ν x * adm.unitNormal x μ * adm.unitNormal x ν =
      -s * (adm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (adm.meanCurv x) ^ 2 - adm.extCurvNormSq x :=
  adm.hamiltonian_constraint hx hg

/-- The ADM momentum constraint for a general lapse and shift. -/
theorem main_adm_momentum_constraint {m : ℕ} {s : ℝ} (adm : ADMMetric m s)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (hg : adm.toMetricField.IsSmooth 2) (i : Fin m) :
    ∑ μ : Fin (m + 1), adm.toMetricField.einstein μ i.succ x * adm.unitNormal x μ =
      (adm.sliceMetric (x 0)).divTensor02
          (fun y a b => adm.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
        partialDeriv i.succ adm.meanCurv x :=
  adm.momentum_constraint hx hg i

/-! ## Integration -/

/-- Divergence theorem on an atlas of coordinate boxes: the total integral of `div V` vanishes
when the normal component of each chart field vanishes on its box faces. -/
theorem main_atlasIntegral_divVector_eq_zero {ι : Type*} [Fintype ι] {n : ℕ}
    (A : MetricAtlas ι (n + 1))
    (a b : ι → Fin (n + 1) → ℝ)
    (hle : ∀ i : ι, a i ≤ b i)
    (hbox : ∀ i : ι, Set.Icc (a i) (b i) ⊆ (A.chart i).domain)
    (V : ι → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hV : ∀ i : ι, ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => V i y μ) (A.chart i).domain)
    (hvanish_hi : ∀ i : ι, ∀ k : Fin (n + 1),
      ∀ y ∈ Set.Icc (a i ∘ k.succAbove) (b i ∘ k.succAbove),
        V i (k.insertNth (b i k) y) k = 0)
    (hvanish_lo : ∀ i : ι, ∀ k : Fin (n + 1),
      ∀ y ∈ Set.Icc (a i ∘ k.succAbove) (b i ∘ k.succAbove),
        V i (k.insertNth (a i k) y) k = 0) :
    (∑ i : ι, ∫ x in Set.Icc (a i) (b i),
      (A.chart i).volDensity x * (A.chart i).divVector (V i) x) = 0 :=
  atlasIntegral_divVector_eq_zero A a b hle hbox V hV hvanish_hi hvanish_lo

/-- In four dimensions the Pfaffian of the Cartan curvature is the Gauss–Bonnet density times
the coframe determinant. -/
theorem main_pfaffianDensity_eq_det_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    e.pfaffianDensity x = (e.coframe x).det * g.gaussBonnetDensity x :=
  e.pfaffianDensity_eq_det_mul_gaussBonnet hx he

/-- Chern–Gauss–Bonnet on a coordinate box: the integrated Gauss–Bonnet density is a boundary
term (the Chern transgression form integrated over the box faces). -/
theorem main_chernGaussBonnet_box {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (he : e.IsSmooth 3) :
    (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) =
      ∑ i : Fin 4,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (a i) y) i)) :=
  e.integral_chernGaussBonnet_box hle hbox he

/-! ## Focusing (chart-level, congruence-level) -/

/-- Raychaudhuri focusing from the strong energy condition for an irrotational geodesic timelike
congruence (shear nonnegativity assumed pointwise). -/
theorem main_raychaudhuri_focusing_of_sec {n : ℕ} (g : MetricField n) (hn : 3 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin n, g.congruenceAccel u α y = 0)
    (hirrot : ∀ α β : Fin n, g.congruenceVorticity u α β x = 0)
    (hσ : 0 ≤ g.congruenceShearSq u x)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) :
    ∑ μ : Fin n, u x μ * partialDeriv μ (g.congruenceExpansion u) x ≤
      -(g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) :=
  g.raychaudhuri_focusing_of_sec hn hx hg hu hu_unit hgeod hirrot hσ hE hsec

/-- A converging, irrotational, geodesic timelike congruence under SEC cannot be future complete
along `γ`, and any integral curve stays in the chart for less than `3 / |θ₀|`. This is a
statement about one congruence on one chart, not a global singularity theorem. -/
theorem main_timelike_congruence_breakdown_of_sec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin 4, g.congruenceAccel u α y = 0)
    {γ : ℝ → Fin 4 → ℝ}
    (hirrot : ∀ t : ℝ, 0 ≤ t →
      ∀ α β : Fin 4, g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin 4, g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t : ℝ, 0 ≤ t → g.SatisfiesSEC T (γ t))
    (hθ₀ : g.congruenceExpansion u (γ 0) < 0) :
    ¬ g.IsFutureCompleteCongruence u γ ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ t ∈ Set.Icc 0 T, γ t ∈ g.domain ∧ HasDerivAt γ (u (γ t)) t) →
        T < -3 / g.congruenceExpansion u (γ 0) :=
  MetricField.timelike_congruence_breakdown_of_sec_4d e hg hu hu_unit hgeod hirrot hE hsec hθ₀

/-- The null analogue for a trapped pair of null congruences under NEC: neither congruence is
future complete along its integral curve, with explicit affine bounds `2 / |θ±|`. -/
theorem main_null_pair_congruence_breakdown_of_nec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {S : Set (Fin 4 → ℝ)} {kPlus kMinus : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (htrapped : g.IsTrappedNullPair S kPlus kMinus)
    {γPlus γMinus : ℝ → Fin 4 → ℝ}
    (hγPlus0 : γPlus 0 ∈ S) (hγMinus0 : γMinus 0 ∈ S)
    {Λ κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hEPlus : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γPlus t) + Λ * g.val (γPlus t) μ ν = κ ^ 2 * T μ ν (γPlus t))
    (hnecPlus : ∀ t : ℝ, 0 ≤ t → g.SatisfiesNEC T (γPlus t))
    (hEMinus : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γMinus t) + Λ * g.val (γMinus t) μ ν = κ ^ 2 * T μ ν (γMinus t))
    (hnecMinus : ∀ t : ℝ, 0 ≤ t → g.SatisfiesNEC T (γMinus t)) :
    ¬ g.IsFutureCompleteCongruence kPlus γPlus ∧
    ¬ g.IsFutureCompleteCongruence kMinus γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ g.domain ∧ HasDerivAt γPlus (kPlus (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ g.domain ∧ HasDerivAt γMinus (kMinus (γMinus t)) t) →
      TPlus < -2 / g.nullExpansion kPlus (γPlus 0) ∧
      TMinus < -2 / g.nullExpansion kMinus (γMinus 0)) :=
  MetricField.null_pair_congruence_breakdown_of_nec_4d e hg htrapped hγPlus0 hγMinus0
    hEPlus hnecPlus hEMinus hnecMinus

/-- Contracting FLRW caustic bound from Friedmann + SEC: if `a > 0` on `[t₀, t₀ + T]`,
`a'(t₀) < 0`, and the Friedmann equations (`Λ = 0`) and the SEC (`0 ≤ ρ + 3 p`) hold there, then
`T < -a t₀ / a' t₀ = -3 / θ(x₀) = 1 / |H₀|` for the comoving congruence. Equivalently, these
hypotheses cannot all hold on an interval of length `3 / |θ(t₀)|` or more. A statement about the
scale-factor ODE and the comoving congruence only; it does not assert that a caustic is reached. -/
theorem main_flrw_caustic_bound_of_sec {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)
    {t₀ T κ : ℝ} (hT : 0 ≤ T) {ρ p : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Set.Icc t₀ (t₀ + T), 0 < a t)
    (ha'_neg : deriv a t₀ < 0)
    (hF1 : ∀ t ∈ Set.Icc t₀ (t₀ + T), 3 * (deriv a t ^ 2 + k) / a t ^ 2 = κ ^ 2 * ρ t)
    (hF2 : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      -(2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2) = κ ^ 2 * p t)
    (hsec : ∀ t ∈ Set.Icc t₀ (t₀ + T), 0 ≤ ρ t + 3 * p t)
    {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ flrwDomain a k) (hx₀_t : x₀ 0 = t₀) :
    T < -3 / (flrw a k ha).congruenceExpansion flrwComoving x₀ :=
  flrw_caustic_bound_of_sec ha hT ha_pos ha'_neg hF1 hF2 hsec hx₀ hx₀_t

/-- The Schwarzschild interior `0 < r < 2M` carries a trapped pair of radial null congruences
with `θ± = -2/r`, and neither is future complete from any interior starting point. -/
theorem main_schwarzschild_interior_trapped_null_pair (M : ℝ) :
    (schwarzschild M).IsTrappedNullPair (schwarzschildInterior M)
      (schwarzschildNullPlus M) (schwarzschildNullMinus M) ∧
    (∀ x ∈ schwarzschildInterior M,
      (schwarzschild M).nullExpansion (schwarzschildNullPlus M) x = -2 / x 1 ∧
      (schwarzschild M).nullExpansion (schwarzschildNullMinus M) x = -2 / x 1) ∧
    (∀ γ : ℝ → Fin 4 → ℝ, γ 0 ∈ schwarzschildInterior M →
      ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullPlus M) γ ∧
      ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullMinus M) γ) :=
  schwarzschild_interior_trapped_null_pair M

/-- The general NEC null-pair theorem instantiated on the Schwarzschild interior with an
interior-adapted orthonormal coframe: integral curves stay in the chart for affine time less
than the starting radius `r₀`. -/
theorem main_schwarzschild_interior_null_pair_breakdown (M : ℝ)
    {γPlus γMinus : ℝ → Fin 4 → ℝ}
    (hγPlus0 : γPlus 0 ∈ schwarzschildInterior M)
    (hγMinus0 : γMinus 0 ∈ schwarzschildInterior M) :
    ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullPlus M) γPlus ∧
    ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullMinus M) γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ schwarzschildDomain M ∧
        HasDerivAt γPlus (schwarzschildNullPlus M (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ schwarzschildDomain M ∧
        HasDerivAt γMinus (schwarzschildNullMinus M (γMinus t)) t) →
      TPlus < γPlus 0 1 ∧ TMinus < γMinus 0 1) :=
  schwarzschild_interior_null_pair_breakdown M hγPlus0 hγMinus0

/-- The general SEC timelike theorem instantiated on a concrete contracting FLRW model
(`a(t) = -t`, `k = 0`, `t < 0`, a perfect fluid with `ρ + 3p = 0`): the comoving congruence
is not future complete and integral curves last less than `|t₀|`. The bound is attained in
the limit by `coastingFLRW_comoving_worldline`. -/
theorem main_coastingFLRW_timelike_congruence_breakdown {κ : ℝ} (hκ : κ ≠ 0)
    {γ : ℝ → Fin 4 → ℝ} (hγ0 : γ 0 ∈ flrwDomain coastingScale 0) (ht₀ : γ 0 0 < 0) :
    ¬ (flrw coastingScale 0 coastingScale_contDiff).IsFutureCompleteCongruence flrwComoving γ ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ t ∈ Set.Icc 0 T,
          γ t ∈ flrwDomain coastingScale 0 ∧ HasDerivAt γ (flrwComoving (γ t)) t) →
        T < -γ 0 0 :=
  coastingFLRW_timelike_congruence_breakdown hκ hγ0 ht₀

end PseudoRiemannian
