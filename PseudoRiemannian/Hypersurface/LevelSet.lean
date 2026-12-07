import PseudoRiemannian.Basic.Riemann
import PseudoRiemannian.Matter.StressEnergy

/-!
# General level-set hypersurfaces, Gauss–Weingarten formulas, and Gauss–Codazzi equations

This file develops the extrinsic geometry of an arbitrary smooth hypersurface `Σ` embedded in an
`(m + 1)`-dimensional pseudo-Riemannian manifold `(M, g)` **without** assuming Gaussian normal
coordinates (allowing arbitrary lapse, shift, and coordinate embedding `ι : U → g.domain`).

## Main definitions
* `LevelSetHypersurface m s`: an `m`-dimensional hypersurface `Σ` parameterized by
  `emb : U → ambient.domain` (`U ⊆ Fin m → ℝ` open) equipped with a unit normal vector field
  `normal` satisfying `g(n, n) = s` (`s² = 1`), `g(n, e_i) = 0`, and non-degenerate induced metric
  `h_{ij} = g_{μν} e_i^μ e_j^ν`.
* `LevelSetHypersurface.ofLevelSet`: constructs a `LevelSetHypersurface` automatically from a
  level-set function `φ` (`φ ∘ emb = const`, `s * g^{αβ} ∂_α φ ∂_β φ > 0`) via
  `n^μ = (1 / √(s * g^{αβ} ∂_α φ ∂_β φ)) * ∑ ν, g^{μν} ∂_ν φ`.
* `tangent`, `inducedMetric`, `normalLower`, `extCurv` (`K_{ij} = e_i^μ e_j^ν ∇_μ n_ν`),
  `extCurvMixed` (`K^i_j = h^{il} K_{lj}`), and `ambientCovDerivAlong` (`D_i V`).

## Main theorems
* `frame_decompose`: completeness of the adapted frame `{n, e_0, …, e_{m-1}}`.
* `extCurv_symm`: symmetry of the extrinsic curvature (`K_{ij} = K_{ji}`).
* `gauss_formula`: `(D_i e_j)^α = ∑ k, \hat{Γ}^k_{ij} e_k^α - s * K_{ij} * n^α`.
* `weingarten_formula`: `∑ μ, e_i^μ ∇_μ n^α = ∑ k, K^k_i e_k^α`.
* `gauss_equation`:
  `∑ μ ν ρ σ, R_{μνρσ} e_i^μ e_j^ν e_k^ρ e_l^σ = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`.
* `codazzi_equation`:
  `∑ μ ν ρ σ, R_{μνρσ} n^μ e_i^ν e_j^ρ e_k^σ = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section ChainRule

/-- Coordinate chain rule for `f ∘ emb` where `emb : (Fin m → ℝ) → (Fin n → ℝ)` and
`f : (Fin n → ℝ) → ℝ`. -/
theorem LevelSetHypersurface.partialDeriv_comp_emb {m n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {emb : (Fin m → ℝ) → (Fin n → ℝ)}
    {y : Fin m → ℝ} (i : Fin m)
    (hf : DifferentiableAt ℝ f (emb y)) (hemb : DifferentiableAt ℝ emb y) :
    partialDeriv i (fun z => f (emb z)) y =
      ∑ μ : Fin n, partialDeriv μ f (emb y) * partialDeriv i (fun z => emb z μ) y := by
  have hcomp : fderiv ℝ (fun z => f (emb z)) y =
      (fderiv ℝ f (emb y)).comp (fderiv ℝ emb y) :=
    fderiv_comp y hf hemb
  have hvec : fderiv ℝ emb y (Pi.single i 1) =
      ∑ μ : Fin n, partialDeriv i (fun z => emb z μ) y • Pi.single μ (1 : ℝ) := by
    ext ν
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hproj : HasFDerivAt (fun x : Fin n → ℝ => x ν)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ν) (emb y) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ν).hasFDerivAt
    have hcomp_ν := hproj.comp y hemb.hasFDerivAt
    have hpd : partialDeriv i (fun z => emb z ν) y =
        (fderiv ℝ emb y (Pi.single i 1)) ν := by
      unfold partialDeriv
      change fderiv ℝ ((fun x : Fin n → ℝ => x ν) ∘ emb) y (Pi.single i 1) = _
      rw [hcomp_ν.fderiv]
      rfl
    exact hpd.symm
  conv_lhs => unfold partialDeriv
  rw [hcomp, ContinuousLinearMap.comp_apply, hvec, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

end ChainRule

/-- A parameterized `m`-dimensional hypersurface `Σ` in an `(m + 1)`-dimensional
pseudo-Riemannian metric field `ambient`, equipped with a unit normal vector field `normal`
of squared norm `s` (`s² = 1`) and non-degenerate induced metric. -/
structure LevelSetHypersurface (m : ℕ) (s : ℝ) where
  /-- Normalization sign squared: `s² = 1` (`s = -1` spacelike in Lorentzian, `s = +1` timelike / Riemannian). -/
  hs : s ^ 2 = 1
  /-- The `(m + 1)`-dimensional ambient pseudo-Riemannian metric field. -/
  ambient : MetricField (m + 1)
  /-- The open coordinate domain of the hypersurface `Σ`. -/
  sliceDomain : Set (Fin m → ℝ)
  /-- Openness of `sliceDomain`. -/
  isOpen_sliceDomain : IsOpen sliceDomain
  /-- Coordinate embedding `ι : U → ambient.domain`. -/
  emb : (Fin m → ℝ) → (Fin (m + 1) → ℝ)
  /-- `emb` maps `sliceDomain` into `ambient.domain`. -/
  emb_maps : Set.MapsTo emb sliceDomain ambient.domain
  /-- Unit normal vector field `n^μ` on `ambient.domain`. -/
  normal : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)
  /-- Unit normalization along `Σ`: `g_{μν} n^μ n^ν = s`. -/
  normal_unit : ∀ y ∈ sliceDomain,
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
      ambient.val (emb y) μ ν * normal (emb y) μ * normal (emb y) ν = s
  /-- Orthogonality of `n` to the pushforward tangent vectors `e_i^ν = ∂_i ι^ν` along `Σ`. -/
  normal_orth : ∀ y ∈ sliceDomain, ∀ i : Fin m,
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
      ambient.val (emb y) μ ν * normal (emb y) μ * partialDeriv i (fun z => emb z ν) y = 0
  /-- Non-degeneracy of the induced metric `h_{ij} = g_{μν} e_i^μ e_j^ν` on `sliceDomain`. -/
  h_det_ne_zero : ∀ y ∈ sliceDomain,
    (Matrix.of fun i j : Fin m =>
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ambient.val (emb y) μ ν * partialDeriv i (fun z => emb z μ) y *
          partialDeriv j (fun z => emb z ν) y).det ≠ 0

namespace LevelSetHypersurface

/-- Construct a `LevelSetHypersurface` from a level-set function `φ` (`φ ∘ emb = c`) with
non-null gradient (`s * g^{αβ} ∂_α φ ∂_β φ > 0`). The unit normal is
`n^μ = (1 / √(s * g^{αβ} ∂_α φ ∂_β φ)) * ∑ ν, g^{μν} ∂_ν φ`. -/
noncomputable def ofLevelSet {m : ℕ} {s : ℝ} (hs : s ^ 2 = 1)
    (ambient : MetricField (m + 1))
    (sliceDomain : Set (Fin m → ℝ)) (isOpen_sliceDomain : IsOpen sliceDomain)
    (emb : (Fin m → ℝ) → (Fin (m + 1) → ℝ))
    (emb_maps : Set.MapsTo emb sliceDomain ambient.domain)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (c : ℝ)
    (hφ_diff : ∀ y ∈ sliceDomain, DifferentiableAt ℝ φ (emb y))
    (hemb_diff : ∀ y ∈ sliceDomain, DifferentiableAt ℝ emb y)
    (hφ_const : ∀ y ∈ sliceDomain, φ (emb y) = c)
    (hgrad_pos : ∀ y ∈ sliceDomain, 0 < s * ambient.gradSq φ (emb y))
    (h_det_ne_zero : ∀ y ∈ sliceDomain,
      (Matrix.of fun i j : Fin m =>
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ambient.val (emb y) μ ν * partialDeriv i (fun z => emb z μ) y *
            partialDeriv j (fun z => emb z ν) y).det ≠ 0) :
    LevelSetHypersurface m s where
  hs := hs
  ambient := ambient
  sliceDomain := sliceDomain
  isOpen_sliceDomain := isOpen_sliceDomain
  emb := emb
  emb_maps := emb_maps
  normal := fun x μ =>
    (1 / Real.sqrt (s * ambient.gradSq φ x)) *
      ∑ ν : Fin (m + 1), ambient.inv x μ ν * partialDeriv ν φ x
  normal_unit := by
    intro y hy
    have hxy : emb y ∈ ambient.domain := emb_maps hy
    have hpos : 0 < s * ambient.gradSq φ (emb y) := hgrad_pos y hy
    set r := 1 / Real.sqrt (s * ambient.gradSq φ (emb y))
    have hr2 : r * r * ambient.gradSq φ (emb y) = s := by
      have hsq : Real.sqrt (s * ambient.gradSq φ (emb y)) ^ 2 = s * ambient.gradSq φ (emb y) :=
        Real.sq_sqrt (le_of_lt hpos)
      have hne : s * ambient.gradSq φ (emb y) ≠ 0 := ne_of_gt hpos
      have hs_ne : s ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hne; exact hne rfl
      have hGne : ambient.gradSq φ (emb y) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hne; exact hne rfl
      have hss : s * s = 1 := by nlinarith [hs]
      have hrr : r * r = 1 / (s * ambient.gradSq φ (emb y)) := by
        dsimp [r]
        rw [one_div_mul_one_div, ← sq, hsq]
      rw [hrr]
      field_simp [hs_ne, hGne]
      exact hs.symm
    have hcontract :
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ambient.val (emb y) μ ν *
            (r * ∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y)) *
            (r * ∑ β : Fin (m + 1), ambient.inv (emb y) ν β * partialDeriv β φ (emb y)) =
        r * r * ambient.gradSq φ (emb y) := by
      have hstep :
          ∀ ν : Fin (m + 1),
            ∑ μ : Fin (m + 1),
              ambient.val (emb y) μ ν *
                (∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y)) =
              partialDeriv ν φ (emb y) := by
        intro ν
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc
          ∑ α : Fin (m + 1), ∑ μ : Fin (m + 1),
              ambient.val (emb y) μ ν * (ambient.inv (emb y) μ α * partialDeriv α φ (emb y))
            = ∑ α : Fin (m + 1),
                (∑ μ : Fin (m + 1), ambient.val (emb y) ν μ * ambient.inv (emb y) μ α) *
                  partialDeriv α φ (emb y) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [ambient.symm_apply hxy μ ν]
              ring
          _ = ∑ α : Fin (m + 1), (if ν = α then (1 : ℝ) else 0) * partialDeriv α φ (emb y) := by
              refine Finset.sum_congr rfl fun α _ => by rw [ambient.sum_mul_inv hxy ν α]
          _ = partialDeriv ν φ (emb y) := by simp
      calc
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ambient.val (emb y) μ ν *
              (r * ∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y)) *
              (r * ∑ β : Fin (m + 1), ambient.inv (emb y) ν β * partialDeriv β φ (emb y))
          = r * r * ∑ ν : Fin (m + 1),
              (∑ μ : Fin (m + 1), ambient.val (emb y) μ ν *
                (∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y))) *
              (∑ β : Fin (m + 1), ambient.inv (emb y) ν β * partialDeriv β φ (emb y)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => by ring
        _ = r * r * ∑ ν : Fin (m + 1),
              partialDeriv ν φ (emb y) *
                (∑ β : Fin (m + 1), ambient.inv (emb y) ν β * partialDeriv β φ (emb y)) := by
            congr 1
            refine Finset.sum_congr rfl fun ν _ => by rw [hstep ν]
        _ = r * r * ambient.gradSq φ (emb y) := by
            unfold MetricField.gradSq
            congr 1
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
    rw [hcontract, hr2]
  normal_orth := by
    intro y hy i
    have hxy : emb y ∈ ambient.domain := emb_maps hy
    set r := 1 / Real.sqrt (s * ambient.gradSq φ (emb y))
    have hchain : ∑ ν : Fin (m + 1),
        partialDeriv ν φ (emb y) * partialDeriv i (fun z => emb z ν) y = 0 := by
      rw [← partialDeriv_comp_emb i (hφ_diff y hy) (hemb_diff y hy)]
      rw [partialDeriv_congr_on i isOpen_sliceDomain hy hφ_const]
      exact partialDeriv_const i c y
    have hstep :
        ∀ ν : Fin (m + 1),
          ∑ μ : Fin (m + 1),
            ambient.val (emb y) μ ν *
              (∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y)) =
            partialDeriv ν φ (emb y) := by
      intro ν
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ α : Fin (m + 1), ∑ μ : Fin (m + 1),
            ambient.val (emb y) μ ν * (ambient.inv (emb y) μ α * partialDeriv α φ (emb y))
          = ∑ α : Fin (m + 1),
              (∑ μ : Fin (m + 1), ambient.val (emb y) ν μ * ambient.inv (emb y) μ α) *
                partialDeriv α φ (emb y) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [ambient.symm_apply hxy μ ν]
            ring
        _ = ∑ α : Fin (m + 1), (if ν = α then (1 : ℝ) else 0) * partialDeriv α φ (emb y) := by
            refine Finset.sum_congr rfl fun α _ => by rw [ambient.sum_mul_inv hxy ν α]
        _ = partialDeriv ν φ (emb y) := by simp
    calc
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ambient.val (emb y) μ ν *
            (r * ∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y)) *
            partialDeriv i (fun z => emb z ν) y
        = r * ∑ ν : Fin (m + 1),
            (∑ μ : Fin (m + 1), ambient.val (emb y) μ ν *
              (∑ α : Fin (m + 1), ambient.inv (emb y) μ α * partialDeriv α φ (emb y))) *
            partialDeriv i (fun z => emb z ν) y := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by ring
      _ = r * ∑ ν : Fin (m + 1),
            partialDeriv ν φ (emb y) * partialDeriv i (fun z => emb z ν) y := by
          congr 1
          refine Finset.sum_congr rfl fun ν _ => by rw [hstep ν]
      _ = 0 := by rw [hchain, mul_zero]
  h_det_ne_zero := h_det_ne_zero

/-- `s * s = 1`. -/
theorem s_mul_s {m : ℕ} {s : ℝ} (ls : LevelSetHypersurface m s) : s * s = 1 := by
  nlinarith [ls.hs]

variable {m : ℕ} {s : ℝ} (ls : LevelSetHypersurface m s)

/-- Pushforward tangent frame vector `e_i^μ(y) = ∂_i ι^μ(y)`. -/
noncomputable def tangent (i : Fin m) (μ : Fin (m + 1)) (y : Fin m → ℝ) : ℝ :=
  partialDeriv i (fun z => ls.emb z μ) y

/-- Orthogonality of `n` to `tangent i` along `Σ`: `∑ μ ν, g_{μν}(ι y) n^μ e_i^ν = 0`. -/
theorem normal_orth_tangent {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain) (i : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ ν * ls.normal (ls.emb y) μ * ls.tangent i ν y = 0 :=
  ls.normal_orth y hy i

/-- The induced `m`-dimensional metric field `h_{ij}(y) = ∑ μ ν, g_{μν}(ι y) e_i^μ(y) e_j^ν(y)`. -/
noncomputable def inducedMetric : MetricField m where
  domain := ls.sliceDomain
  isOpen_domain := ls.isOpen_sliceDomain
  val := fun y => Matrix.of fun i j =>
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ ν * ls.tangent i μ y * ls.tangent j ν y
  symm := by
    intro y hy
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [ls.ambient.symm_apply (ls.emb_maps hy) ν μ]
    ring
  det_ne_zero := ls.h_det_ne_zero

/-- Lowered unit normal covector `n_μ(x) = ∑ ν, g_{μν}(x) n^ν(x)`. -/
noncomputable def normalLower (μ : Fin (m + 1)) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ ν : Fin (m + 1), ls.ambient.val x μ ν * ls.normal x ν

/-- Extrinsic curvature (second fundamental form) defined from the ambient covariant derivative
of the unit normal: `K_{ij}(y) = ∑ μ ν, e_i^μ(y) e_j^ν(y) (∑ α, g_{να}(ι y) ∇_μ n^α(ι y))`. -/
noncomputable def extCurv (i j : Fin m) (y : Fin m → ℝ) : ℝ :=
  ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
    ls.tangent i μ y * ls.tangent j ν y *
      (∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) ν α * ls.ambient.covDerivVector ls.normal μ α (ls.emb y))

/-- Mixed extrinsic curvature `K^i_j(y) = ∑ l, h^{il}(y) K_{lj}(y)`. -/
noncomputable def extCurvMixed (i j : Fin m) (y : Fin m → ℝ) : ℝ :=
  ∑ l : Fin m, ls.inducedMetric.inv y i l * ls.extCurv l j y

/-- Ambient directional covariant derivative `(D_i V)^α(y) = ∂_i V^α(y) + ∑ μ ν, Γ^α_{μν}(ι y) e_i^μ(y) V^ν(y)`
of a vector field `V` along `Σ` in the coordinate tangent direction `e_i`. -/
noncomputable def ambientCovDerivAlong (V : (Fin m → ℝ) → Fin (m + 1) → ℝ)
    (i : Fin m) (α : Fin (m + 1)) (y : Fin m → ℝ) : ℝ :=
  partialDeriv i (fun z => V z α) y +
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
      ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent i μ y * V y ν

/-- Componentwise `C^k` regularity of the embedding `emb` on `sliceDomain`. -/
def IsSmoothEmb (k : WithTop ℕ∞) : Prop :=
  ∀ μ : Fin (m + 1), ContDiffOn ℝ k (fun y => ls.emb y μ) ls.sliceDomain

/-- Componentwise `C^k` regularity of the unit normal `normal` on `ambient.domain`. -/
def IsSmoothNormal (k : WithTop ℕ∞) : Prop :=
  ∀ μ : Fin (m + 1), ContDiffOn ℝ k (fun x => ls.normal x μ) ls.ambient.domain

section Regularity

theorem IsSmoothEmb.of_le {ls : LevelSetHypersurface m s} {k l : WithTop ℕ∞}
    (h : ls.IsSmoothEmb k) (hle : l ≤ k) :
    ls.IsSmoothEmb l :=
  fun μ => (h μ).of_le hle

theorem IsSmoothNormal.of_le {ls : LevelSetHypersurface m s} {k l : WithTop ℕ∞}
    (h : ls.IsSmoothNormal k) (hle : l ≤ k) :
    ls.IsSmoothNormal l :=
  fun μ => (h μ).of_le hle

theorem contDiffOn_emb {k : WithTop ℕ∞} (hemb : ls.IsSmoothEmb k) :
    ContDiffOn ℝ k ls.emb ls.sliceDomain :=
  contDiffOn_pi.mpr hemb

theorem differentiableAt_emb {k : WithTop ℕ∞} {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hk : 1 ≤ k) (hemb : ls.IsSmoothEmb k) :
    DifferentiableAt ℝ ls.emb y :=
  differentiableAt_of_contDiffOn ls.isOpen_sliceDomain hy hk (ls.contDiffOn_emb hemb)

theorem contDiffOn_tangent {k : WithTop ℕ∞} (hemb : ls.IsSmoothEmb (k + 1))
    (i : Fin m) (μ : Fin (m + 1)) :
    ContDiffOn ℝ k (ls.tangent i μ) ls.sliceDomain :=
  contDiffOn_partialDeriv i ls.isOpen_sliceDomain (hemb μ)

theorem differentiableAt_tangent {k : WithTop ℕ∞} {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hk : 2 ≤ k) (hemb : ls.IsSmoothEmb k) (i : Fin m) (μ : Fin (m + 1)) :
    DifferentiableAt ℝ (ls.tangent i μ) y :=
  differentiableAt_partialDeriv i ls.isOpen_sliceDomain hy hk (hemb μ)

theorem differentiableAt_normal {k : WithTop ℕ∞} {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hk : 1 ≤ k) (hn : ls.IsSmoothNormal k) (μ : Fin (m + 1)) :
    DifferentiableAt ℝ (fun x => ls.normal x μ) (ls.emb y) :=
  differentiableAt_of_contDiffOn ls.ambient.isOpen_domain (ls.emb_maps hy) hk (hn μ)

theorem contDiffOn_ambient_val_comp {k : WithTop ℕ∞} (hg : ls.ambient.IsSmooth k)
    (hemb : ls.IsSmoothEmb k) (μ ν : Fin (m + 1)) :
    ContDiffOn ℝ k (fun y => ls.ambient.val (ls.emb y) μ ν) ls.sliceDomain :=
  (hg μ ν).comp (ls.contDiffOn_emb hemb) ls.emb_maps

theorem inducedMetric_isSmooth {k : WithTop ℕ∞} (hg : ls.ambient.IsSmooth k)
    (hemb : ls.IsSmoothEmb (k + 1)) :
    ls.inducedMetric.IsSmooth k := by
  intro i j
  have hemb_k : ls.IsSmoothEmb k := hemb.of_le le_self_add
  simp only [inducedMetric, Matrix.of_apply]
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  exact ((ls.contDiffOn_ambient_val_comp hg hemb_k μ ν).mul
    (ls.contDiffOn_tangent hemb i μ)).mul (ls.contDiffOn_tangent hemb j ν)

theorem contDiffOn_covDerivVector_normal {k : WithTop ℕ∞}
    (hg : ls.ambient.IsSmooth (k + 1)) (hn : ls.IsSmoothNormal (k + 1))
    (μ α : Fin (m + 1)) :
    ContDiffOn ℝ k (ls.ambient.covDerivVector ls.normal μ α) ls.ambient.domain := by
  unfold MetricField.covDerivVector
  refine (contDiffOn_partialDeriv μ ls.ambient.isOpen_domain (hn α)).add ?_
  refine ContDiffOn.sum fun σ _ => ?_
  exact (ls.ambient.contDiffOn_christoffel hg α μ σ).mul ((hn σ).of_le le_self_add)

theorem contDiffOn_extCurv {k : WithTop ℕ∞}
    (hg : ls.ambient.IsSmooth (k + 1))
    (hemb : ls.IsSmoothEmb (k + 1))
    (hn : ls.IsSmoothNormal (k + 1)) (i j : Fin m) :
    ContDiffOn ℝ k (ls.extCurv i j) ls.sliceDomain := by
  have hg_k : ls.ambient.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  have hemb_k : ls.IsSmoothEmb k := hemb.of_le le_self_add
  unfold extCurv
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  refine ((ls.contDiffOn_tangent hemb i μ).mul (ls.contDiffOn_tangent hemb j ν)).mul ?_
  refine ContDiffOn.sum fun α _ => ?_
  exact (ls.contDiffOn_ambient_val_comp hg_k hemb_k ν α).mul
    ((ls.contDiffOn_covDerivVector_normal hg hn μ α).comp
      (ls.contDiffOn_emb hemb_k) ls.emb_maps)

theorem differentiableAt_extCurv {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 2) (hn : ls.IsSmoothNormal 2)
    (i j : Fin m) :
    DifferentiableAt ℝ (ls.extCurv i j) y := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have h1 : ContDiffOn ℝ 1 (ls.extCurv i j) ls.sliceDomain :=
    ls.contDiffOn_extCurv (k := 1) (h11.symm ▸ hg) (h11.symm ▸ hemb) (h11.symm ▸ hn) i j
  exact differentiableAt_of_contDiffOn ls.isOpen_sliceDomain hy le_rfl h1

end Regularity

section FrameDecomposition

/-- `∑ μ, normalLower μ (emb y) * normal (emb y) μ = s`. -/
theorem sum_normalLower_mul_normal {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain) :
    ∑ μ : Fin (m + 1), ls.normalLower μ (ls.emb y) * ls.normal (ls.emb y) μ = s := by
  unfold normalLower
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  convert ls.normal_unit y hy using 2 with μ
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [ls.ambient.symm_apply (ls.emb_maps hy) ν μ]

/-- `∑ μ, normalLower μ (emb y) * tangent i μ y = 0`. -/
theorem sum_normalLower_mul_tangent {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain) (i : Fin m) :
    ∑ μ : Fin (m + 1), ls.normalLower μ (ls.emb y) * ls.tangent i μ y = 0 := by
  unfold normalLower tangent
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  convert ls.normal_orth y hy i using 2 with μ
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [ls.ambient.symm_apply (ls.emb_maps hy) ν μ]

/-- Completeness / frame decomposition for the adapted basis `{n, e_0, …, e_{m-1}}`:
any vector `v ∈ ℝ^{m+1}` at `emb y` is uniquely determined by its `g`-inner products with
`n` and `e_0, …, e_{m-1}`:
`v α = s * (∑ β, n_β v β) * n^α + ∑ k, (∑ l, h^{kl} * ∑ γ β, g_{γβ} e_l^γ v β) * e_k^α`. -/
theorem frame_decompose {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (v : Fin (m + 1) → ℝ) (α : Fin (m + 1)) :
    v α =
      s * (∑ β : Fin (m + 1), ls.normalLower β (ls.emb y) * v β) * ls.normal (ls.emb y) α +
      ∑ k : Fin m,
        (∑ l : Fin m, ls.inducedMetric.inv y k l *
          ∑ γ : Fin (m + 1), ∑ β : Fin (m + 1),
            ls.ambient.val (ls.emb y) γ β * ls.tangent l γ y * v β) *
        ls.tangent k α y := by
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  -- Frame matrix `E` with row `0` = `n` and row `i.succ` = `e_i`
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun p β =>
    Fin.cases (ls.normal (ls.emb y) β) (fun i => ls.tangent i β y) p
  -- Inverse Gram matrix `Ginv = diag(s, h⁻¹)`
  let Ginv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun p q =>
    Fin.cases
      (Fin.cases s (fun _ => 0) q)
      (fun i => Fin.cases 0 (fun j => ls.inducedMetric.inv y i j) q)
      p
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := E * ls.ambient.val (ls.emb y)
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Eᵀ
  have hAB : ∀ p q : Fin (m + 1), (A * B) p q =
      Fin.cases
        (Fin.cases s (fun _ => 0) q)
        (fun i => Fin.cases 0 (fun j => ls.inducedMetric.val y i j) q)
        p := by
    intro p q
    refine Fin.cases ?_ ?_ p <;> refine Fin.cases ?_ ?_ q
    · -- (0, 0)
      simp only [Matrix.mul_apply, A, B, E, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      convert ls.normal_unit y hy using 2 with μ
      refine Finset.sum_congr rfl fun ν _ => by ring
    · -- (0, j.succ)
      intro j
      simp only [Matrix.mul_apply, A, B, E, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, tangent]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      convert ls.normal_orth y hy j using 2 with μ
      refine Finset.sum_congr rfl fun ν _ => by ring
    · -- (i.succ, 0)
      intro i
      simp only [Matrix.mul_apply, A, B, E, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, tangent]
      simp_rw [Finset.sum_mul]
      convert ls.normal_orth y hy i using 2 with μ
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [ls.ambient.symm_apply hxy ν μ]
      ring
    · -- (i.succ, j.succ)
      intro i j
      simp only [Matrix.mul_apply, A, B, E, Matrix.transpose_apply, Matrix.of_apply,
        Fin.cases_succ, inducedMetric]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hleft : (Ginv * A) * B = 1 := by
    rw [Matrix.mul_assoc]
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ p <;> refine Fin.cases ?_ ?_ q
    · simp [Ginv, hAB, ls.s_mul_s]
    · intro j
      simp [Ginv, hAB]
      exact (Fin.succ_ne_zero j).symm
    · intro i
      simp [Ginv, hAB]
    · intro i j
      simp only [Ginv, hAB, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [ls.inducedMetric.sum_inv_mul hy j i]
      simp [Fin.succ_inj]
  have hright : B * (Ginv * A) = 1 := mul_eq_one_comm.mp hleft
  have hid : ∀ β : Fin (m + 1), (B * (Ginv * A)) α β = if α = β then 1 else 0 := by
    intro β
    have h := congrFun (congrFun hright α) β
    simpa [Matrix.one_apply] using h
  have hv : v α = ∑ β : Fin (m + 1), (B * (Ginv * A)) α β * v β := by
    simp_rw [hid]
    simp
  rw [hv]
  have hA0 : ∀ β : Fin (m + 1), A 0 β = ls.normalLower β (ls.emb y) := by
    intro β
    simp only [A, E, Matrix.mul_apply, Matrix.of_apply, Fin.cases_zero, normalLower]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [ls.ambient.symm_apply hxy γ β, mul_comm]
  have hAs : ∀ (l : Fin m) (β : Fin (m + 1)),
      A l.succ β = ∑ γ : Fin (m + 1), ls.ambient.val (ls.emb y) γ β * ls.tangent l γ y := by
    intro l β
    simp only [A, E, Matrix.mul_apply, Matrix.of_apply, Fin.cases_succ]
    refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
  have hexpand : ∀ β : Fin (m + 1),
      (B * (Ginv * A)) α β * v β =
        s * (ls.normalLower β (ls.emb y) * v β) * ls.normal (ls.emb y) α +
        ∑ k : Fin m,
          (∑ l : Fin m, ls.inducedMetric.inv y k l *
            (∑ γ : Fin (m + 1), ls.ambient.val (ls.emb y) γ β * ls.tangent l γ y * v β)) *
          ls.tangent k α y := by
    intro β
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [B, E, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Matrix.mul_apply, Ginv]
    have h0 :
        ls.normal (ls.emb y) α *
          (∑ q : Fin (m + 1),
            (Fin.cases s (fun _ => (0 : ℝ)) q) * A q β) * v β =
        s * (ls.normalLower β (ls.emb y) * v β) * ls.normal (ls.emb y) α := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, hA0]
      ring
    have hs_part :
        (∑ k : Fin m, ls.tangent k α y *
          (∑ q : Fin (m + 1),
            (Fin.cases (0 : ℝ) (fun l => ls.inducedMetric.inv y k l) q) * A q β)) * v β =
        ∑ k : Fin m,
          (∑ l : Fin m, ls.inducedMetric.inv y k l *
            (∑ γ : Fin (m + 1), ls.ambient.val (ls.emb y) γ β * ls.tangent l γ y * v β)) *
          ls.tangent k α y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hAs l β, ← Finset.sum_mul]
      ring
    rw [add_mul, h0, hs_part]
  simp_rw [hexpand, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]

end FrameDecomposition

section GaussWeingarten

/-- Metric compatibility of `ambientCovDerivAlong` along `Σ`:
`∂_i (∑ α β, g_{αβ}(ι z) U^α(z) V^β(z)) = ∑ α β, g_{αβ}(ι y) (D_i U)^α V^β + ∑ α β, g_{αβ}(ι y) U^α (D_i V)^β`. -/
theorem partialDeriv_inner_eq_ambientCovDerivAlong {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 1)
    {U V : (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hU : ∀ α, DifferentiableAt ℝ (fun z => U z α) y)
    (hV : ∀ β, DifferentiableAt ℝ (fun z => V z β) y)
    (i : Fin m) :
    partialDeriv i (fun z => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb z) α β * U z α * V z β) y =
      (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * ls.ambientCovDerivAlong U i α y * V y β) +
      (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * U y α * ls.ambientCovDerivAlong V i β y) := by
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  have hemb_d : DifferentiableAt ℝ ls.emb y := ls.differentiableAt_emb hy le_rfl hemb
  have hg_comp : ∀ α β, DifferentiableAt ℝ (fun z => ls.ambient.val (ls.emb z) α β) y :=
    fun α β => (ls.ambient.differentiableAt_val hxy le_rfl hg α β).comp y hemb_d
  rw [partialDeriv_sum Finset.univ i fun α _ =>
    DifferentiableAt.fun_sum fun β _ => ((hg_comp α β).fun_mul (hU α)).fun_mul (hV β)]
  have hterm : ∀ α : Fin (m + 1),
      partialDeriv i (fun z => ∑ β : Fin (m + 1),
          ls.ambient.val (ls.emb z) α β * U z α * V z β) y =
        ∑ β : Fin (m + 1),
          (partialDeriv i (fun z => ls.ambient.val (ls.emb z) α β) y * U y α * V y β +
           ls.ambient.val (ls.emb y) α β * partialDeriv i (fun z => U z α) y * V y β +
           ls.ambient.val (ls.emb y) α β * U y α * partialDeriv i (fun z => V z β) y) := by
    intro α
    rw [partialDeriv_sum Finset.univ i fun β _ => ((hg_comp α β).fun_mul (hU α)).fun_mul (hV β)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_mul i ((hg_comp α β).fun_mul (hU α)) (hV β),
        partialDeriv_mul i (hg_comp α β) (hU α)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdg :
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        partialDeriv i (fun z => ls.ambient.val (ls.emb z) α β) y * U y α * V y β =
      (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent i μ y * U y ν) * V y β) +
      (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * U y α *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel β μ ν (ls.emb y) * ls.tangent i μ y * V y ν)) := by
    have h1 : ∀ α β : Fin (m + 1),
        partialDeriv i (fun z => ls.ambient.val (ls.emb z) α β) y * U y α * V y β =
        (∑ μ : Fin (m + 1), ∑ ρ : Fin (m + 1),
          ls.ambient.christoffel ρ μ α (ls.emb y) * ls.ambient.val (ls.emb y) ρ β *
            ls.tangent i μ y * U y α * V y β) +
        (∑ μ : Fin (m + 1), ∑ ρ : Fin (m + 1),
          ls.ambient.christoffel ρ μ β (ls.emb y) * ls.ambient.val (ls.emb y) α ρ *
            ls.tangent i μ y * U y α * V y β) := by
      intro α β
      rw [partialDeriv_comp_emb i (ls.ambient.differentiableAt_val hxy le_rfl hg α β) hemb_d]
      have hmc : ∀ μ,
          partialDeriv μ (fun x => ls.ambient.val x α β) (ls.emb y) =
            (∑ ρ : Fin (m + 1), ls.ambient.christoffel ρ μ α (ls.emb y) * ls.ambient.val (ls.emb y) ρ β) +
            (∑ ρ : Fin (m + 1), ls.ambient.christoffel ρ μ β (ls.emb y) * ls.ambient.val (ls.emb y) α ρ) :=
        fun μ => ls.ambient.partialDeriv_val_eq_christoffel hxy μ α β
      simp_rw [hmc, add_mul, Finset.sum_add_distrib]
      rw [add_mul, add_mul]
      congr 1 <;> (
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        rfl)
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · -- First term: swap α ↔ ρ
      conv_rhs =>
        arg 2; ext α; arg 2; ext β
        rw [Finset.mul_sum, Finset.sum_mul]
        arg 2; ext μ; rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      trans (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ ρ : Fin (m + 1),
        ls.ambient.christoffel ρ μ α (ls.emb y) * ls.ambient.val (ls.emb y) ρ β *
          ls.tangent i μ y * U y α * V y β)
      · rw [Finset.sum_comm]
      · trans (∑ μ : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ α : Fin (m + 1),
          ls.ambient.christoffel ρ μ α (ls.emb y) * ls.ambient.val (ls.emb y) ρ β *
            ls.tangent i μ y * U y α * V y β)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun α _ => by ring
    · -- Second term: swap β ↔ ρ
      refine Finset.sum_congr rfl fun α _ => ?_
      conv_rhs =>
        arg 2; ext β
        rw [Finset.mul_sum]
        arg 2; ext μ; rw [Finset.mul_sum]
      trans (∑ μ : Fin (m + 1), ∑ β : Fin (m + 1), ∑ ρ : Fin (m + 1),
        ls.ambient.christoffel ρ μ β (ls.emb y) * ls.ambient.val (ls.emb y) α ρ *
          ls.tangent i μ y * U y α * V y β)
      · rw [Finset.sum_comm]
      · trans (∑ μ : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ β : Fin (m + 1),
          ls.ambient.christoffel ρ μ β (ls.emb y) * ls.ambient.val (ls.emb y) α ρ *
            ls.tangent i μ y * U y α * V y β)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun β _ => by ring
  rw [hdg]
  unfold ambientCovDerivAlong
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- `D_i (n ∘ emb)^α = ∑ μ, e_i^μ ∇_μ n^α`. -/
theorem ambientCovDerivAlong_normal {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hemb : ls.IsSmoothEmb 1) (hn : ls.IsSmoothNormal 1)
    (i : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i α y =
      ∑ μ : Fin (m + 1), ls.tangent i μ y * ls.ambient.covDerivVector ls.normal μ α (ls.emb y) := by
  unfold ambientCovDerivAlong MetricField.covDerivVector
  rw [partialDeriv_comp_emb i (ls.differentiableAt_normal hy le_rfl hn α)
      (ls.differentiableAt_emb hy le_rfl hemb)]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, tangent]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- Symmetry of the ambient directional covariant derivative of tangent vectors:
`(D_i e_j)^α = (D_j e_i)^α`. -/
theorem ambientCovDerivAlong_tangent_symm {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hemb : ls.IsSmoothEmb 2) (i j : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z β => ls.tangent j β z) i α y =
      ls.ambientCovDerivAlong (fun z β => ls.tangent i β z) j α y := by
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  unfold ambientCovDerivAlong tangent
  rw [partialDeriv_comm i j ls.isOpen_sliceDomain hy (hemb α)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [ls.ambient.christoffel_symm hxy α ν μ]
  ring

/-- `extCurv i j y = ∑ α β, g_{αβ}(ι y) e_j^α (D_i (n ∘ emb))^β`. -/
theorem extCurv_eq_inner_ambientCovDerivAlong_normal {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hemb : ls.IsSmoothEmb 1) (hn : ls.IsSmoothNormal 1) (i j : Fin m) :
    ls.extCurv i j y =
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * ls.tangent j α y *
          ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i β y := by
  unfold extCurv
  simp_rw [ls.ambientCovDerivAlong_normal hy hemb hn i]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  conv_rhs =>
    arg 2; ext α; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

/-- Normal contraction of `D_i e_j`: `∑ α, n_α (D_i e_j)^α = -K_{ij}`. -/
theorem sum_normalLower_mul_ambientCovDerivAlong_tangent {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 2) (hn : ls.IsSmoothNormal 1)
    (i j : Fin m) :
    ∑ α : Fin (m + 1), ls.normalLower α (ls.emb y) *
        ls.ambientCovDerivAlong (fun z β => ls.tangent j β z) i α y =
      -ls.extCurv i j y := by
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  have hn_comp : ∀ α, DifferentiableAt ℝ (fun z => ls.normal (ls.emb z) α) y :=
    fun α => (ls.differentiableAt_normal hy le_rfl hn α).comp y
      (ls.differentiableAt_emb hy le_rfl hemb1)
  have ht_d : ∀ β, DifferentiableAt ℝ (fun z => ls.tangent j β z) y :=
    fun β => ls.differentiableAt_tangent hy le_rfl hemb j β
  have h0 : partialDeriv i (fun z => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      ls.ambient.val (ls.emb z) α β * ls.normal (ls.emb z) α * ls.tangent j β z) y = 0 := by
    rw [partialDeriv_congr_on i ls.isOpen_sliceDomain hy (fun z hz => ls.normal_orth_tangent hz j)]
    exact partialDeriv_const i 0 y
  rw [ls.partialDeriv_inner_eq_ambientCovDerivAlong hy hg hemb1 hn_comp ht_d i] at h0
  have h1 :
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β *
          ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i α y * ls.tangent j β y =
      ls.extCurv i j y := by
    rw [ls.extCurv_eq_inner_ambientCovDerivAlong_normal hy hemb1 hn i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [ls.ambient.symm_apply hxy β α]
    ring
  have h2 :
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * ls.normal (ls.emb y) α *
          ls.ambientCovDerivAlong (fun z γ => ls.tangent j γ z) i β y =
      ∑ β : Fin (m + 1), ls.normalLower β (ls.emb y) *
        ls.ambientCovDerivAlong (fun z γ => ls.tangent j γ z) i β y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    unfold normalLower
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ls.ambient.symm_apply hxy α β]
  rw [h1, h2] at h0
  linarith

/-- **Symmetry of the extrinsic curvature**: `K_{ij}(y) = K_{ji}(y)`. -/
theorem extCurv_symm {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 2) (hn : ls.IsSmoothNormal 1)
    (i j : Fin m) :
    ls.extCurv i j y = ls.extCurv j i y := by
  have h1 := ls.sum_normalLower_mul_ambientCovDerivAlong_tangent hy hg hemb hn i j
  have h2 := ls.sum_normalLower_mul_ambientCovDerivAlong_tangent hy hg hemb hn j i
  have h3 :
      ∑ α : Fin (m + 1), ls.normalLower α (ls.emb y) *
          ls.ambientCovDerivAlong (fun z β => ls.tangent j β z) i α y =
      ∑ α : Fin (m + 1), ls.normalLower α (ls.emb y) *
          ls.ambientCovDerivAlong (fun z β => ls.tangent i β z) j α y :=
    Finset.sum_congr rfl fun α _ => by rw [ls.ambientCovDerivAlong_tangent_symm hy hemb i j α]
  linarith

/-- Normal contraction of `D_i (n ∘ emb)` vanishes: `∑ α, n_α (D_i (n ∘ emb))^α = 0`. -/
theorem sum_normalLower_mul_ambientCovDerivAlong_normal {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 1) (hn : ls.IsSmoothNormal 1)
    (i : Fin m) :
    ∑ α : Fin (m + 1), ls.normalLower α (ls.emb y) *
        ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i α y = 0 := by
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  have hn_comp : ∀ α, DifferentiableAt ℝ (fun z => ls.normal (ls.emb z) α) y :=
    fun α => (ls.differentiableAt_normal hy le_rfl hn α).comp y
      (ls.differentiableAt_emb hy le_rfl hemb)
  have h0 : partialDeriv i (fun z => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      ls.ambient.val (ls.emb z) α β * ls.normal (ls.emb z) α * ls.normal (ls.emb z) β) y = 0 := by
    rw [partialDeriv_congr_on i ls.isOpen_sliceDomain hy (fun z hz => ls.normal_unit z hz)]
    exact partialDeriv_const i s y
  rw [ls.partialDeriv_inner_eq_ambientCovDerivAlong hy hg hemb hn_comp hn_comp i] at h0
  have heq :
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β *
          ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i α y * ls.normal (ls.emb y) β =
      ∑ β : Fin (m + 1), ls.normalLower β (ls.emb y) *
        ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i β y := by
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold normalLower
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => by ring
  have heq2 :
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * ls.normal (ls.emb y) α *
          ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i β y =
      ∑ β : Fin (m + 1), ls.normalLower β (ls.emb y) *
        ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i β y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    unfold normalLower
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ls.ambient.symm_apply hxy α β]
  rw [heq, heq2] at h0
  linarith

/-- Tangential contraction of `D_i e_j` equals the induced Christoffel symbol of the first kind:
`∑ α β, g_{αβ}(ι y) e_l^α (D_i e_j)^β = \hat{Γ}_{l, ij}(y)` (Koszul formula). -/
theorem sum_tangent_mul_ambientCovDerivAlong_tangent {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 2) (l i j : Fin m) :
    ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ls.ambient.val (ls.emb y) α β * ls.tangent l α y *
          ls.ambientCovDerivAlong (fun z γ => ls.tangent j γ z) i β y =
      ls.inducedMetric.christoffelLower l i j y := by
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  have ht_d : ∀ a β, DifferentiableAt ℝ (fun z => ls.tangent a β z) y :=
    fun a β => ls.differentiableAt_tangent hy le_rfl hemb a β
  let G : Fin m → Fin m → Fin m → ℝ := fun a b c =>
    ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      ls.ambient.val (ls.emb y) α β * ls.tangent a α y *
        ls.ambientCovDerivAlong (fun z γ => ls.tangent c γ z) b β y
  have hG_symm : ∀ a b c, G a b c = G a c b := by
    intro a b c
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [ls.ambientCovDerivAlong_tangent_symm hy hemb b c β]
  have hdh : ∀ a b c,
      partialDeriv a (fun z => ls.inducedMetric.val z b c) y = G c a b + G b a c := by
    intro a b c
    change partialDeriv a (fun z => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      ls.ambient.val (ls.emb z) α β * ls.tangent b α z * ls.tangent c β z) y = _
    rw [ls.partialDeriv_inner_eq_ambientCovDerivAlong hy hg hemb1 (ht_d b) (ht_d c) a]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [ls.ambient.symm_apply hxy β α]
    ring
  change G l i j = _
  unfold MetricField.christoffelLower
  rw [hdh i j l, hdh j i l, hdh l i j, hG_symm l j i, hG_symm j l i, hG_symm i l j]
  ring

/-- **Gauss formula**: the ambient directional covariant derivative of a tangent vector decomposes
into its intrinsic tangential part and extrinsic normal part:
`∂_i e_j^α + ∑ μ ν, Γ^α_{μν} e_i^μ e_j^ν = ∑ k, \hat{Γ}^k_{ij} e_k^α - s * K_{ij} * n^α`. -/
theorem gauss_formula {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 2) (hn : ls.IsSmoothNormal 1)
    (i j : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z β => ls.tangent j β z) i α y =
      (∑ k : Fin m, ls.inducedMetric.christoffel k i j y * ls.tangent k α y) -
        s * ls.extCurv i j y * ls.normal (ls.emb y) α := by
  rw [ls.frame_decompose hy (fun β => ls.ambientCovDerivAlong (fun z γ => ls.tangent j γ z) i β y) α,
      ls.sum_normalLower_mul_ambientCovDerivAlong_tangent hy hg hemb hn i j]
  have htan : ∀ k : Fin m,
      ∑ l : Fin m, ls.inducedMetric.inv y k l *
        (∑ γ : Fin (m + 1), ∑ β : Fin (m + 1),
          ls.ambient.val (ls.emb y) γ β * ls.tangent l γ y *
            ls.ambientCovDerivAlong (fun z δ => ls.tangent j δ z) i β y) =
      ls.inducedMetric.christoffel k i j y := by
    intro k
    unfold MetricField.christoffel
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ls.sum_tangent_mul_ambientCovDerivAlong_tangent hy hg hemb l i j]
  simp_rw [htan]
  ring

/-- **Weingarten formula**: the ambient covariant derivative of the unit normal along `e_i` is
purely tangential with coefficients `K^k_i = ∑ l, h^{kl} K_{li}`:
`∑ μ, e_i^μ ∇_μ n^α = ∑ k, K^k_i e_k^α`. -/
theorem weingarten_formula {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 1) (hemb : ls.IsSmoothEmb 2) (hn : ls.IsSmoothNormal 1)
    (i : Fin m) (α : Fin (m + 1)) :
    ∑ μ : Fin (m + 1), ls.tangent i μ y * ls.ambient.covDerivVector ls.normal μ α (ls.emb y) =
      ∑ k : Fin m, ls.extCurvMixed k i y * ls.tangent k α y := by
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  rw [← ls.ambientCovDerivAlong_normal hy hemb1 hn i α]
  rw [ls.frame_decompose hy (fun β => ls.ambientCovDerivAlong (fun z => ls.normal (ls.emb z)) i β y) α,
      ls.sum_normalLower_mul_ambientCovDerivAlong_normal hy hg hemb1 hn i,
      mul_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold extCurvMixed
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← ls.extCurv_eq_inner_ambientCovDerivAlong_normal hy hemb1 hn i l,
      ls.extCurv_symm hy hg hemb hn i l]

end GaussWeingarten

section GaussCodazzi

/-- **Ricci commutator identity** along `Σ`: for any `C^2` vector field `V` along `Σ`,
`(D_k (D_l V) - D_l (D_k V))^α = ∑ ν ρ σ, R^α_{νρσ}(ι y) V^ν(y) e_k^ρ(y) e_l^σ(y)`. -/
theorem ambientCovDerivAlong_comm {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 2)
    {V : (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hV : ∀ α, ContDiffOn ℝ 2 (fun z => V z α) ls.sliceDomain)
    (k l : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong V l β z) k α y -
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong V k β z) l α y =
    ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
      ls.ambient.riemann α ν ρ σ (ls.emb y) * V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  have hemb_d : DifferentiableAt ℝ ls.emb y := ls.differentiableAt_emb hy le_rfl hemb1
  have hΓ_d : ∀ a b c, DifferentiableAt ℝ (ls.ambient.christoffel a b c) (ls.emb y) :=
    fun a b c => ls.ambient.differentiableAt_christoffel hxy hg a b c
  have hΓ_comp : ∀ a b c, DifferentiableAt ℝ (fun z => ls.ambient.christoffel a b c (ls.emb z)) y :=
    fun a b c => (hΓ_d a b c).comp y hemb_d
  have hV_d : ∀ β, DifferentiableAt ℝ (fun z => V z β) y :=
    fun β => differentiableAt_of_contDiffOn ls.isOpen_sliceDomain hy (by norm_num) (hV β)
  have hdV_d : ∀ p β, DifferentiableAt ℝ (partialDeriv p (fun z => V z β)) y :=
    fun p β => differentiableAt_partialDeriv p ls.isOpen_sliceDomain hy le_rfl (hV β)
  have ht_d : ∀ p μ, DifferentiableAt ℝ (ls.tangent p μ) y :=
    fun p μ => ls.differentiableAt_tangent hy le_rfl hemb p μ
  have hexpand : ∀ p q : Fin m,
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong V q β z) p α y =
        partialDeriv p (partialDeriv q (fun z => V z α)) y +
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          (∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
            ls.tangent p ρ y) * ls.tangent q μ y * V y ν) +
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv p (ls.tangent q μ) y * V y ν) +
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent q μ y *
            partialDeriv p (fun z => V z ν) y) +
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.tangent p ρ y *
            partialDeriv q (fun z => V z σ) y) +
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.ambient.christoffel σ μ ν (ls.emb y) *
            ls.tangent p ρ y * ls.tangent q μ y * V y ν) := by
    intro p q
    unfold ambientCovDerivAlong
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α μ ν (ls.emb z) * ls.tangent q μ z * V z ν) y :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)
    rw [partialDeriv_add p (hdV_d q α) hsum_d]
    rw [partialDeriv_sum Finset.univ p fun μ _ =>
      DifferentiableAt.fun_sum fun ν _ => ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)]
    have hpd_inner : ∀ μ : Fin (m + 1),
        partialDeriv p (fun z => ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb z) * ls.tangent q μ z * V z ν) y =
          ∑ ν : Fin (m + 1),
            ((∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
                ls.tangent p ρ y) * ls.tangent q μ y * V y ν +
             ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv p (ls.tangent q μ) y * V y ν +
             ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent q μ y *
               partialDeriv p (fun z => V z ν) y) := by
      intro μ
      rw [partialDeriv_sum Finset.univ p fun ν _ =>
        ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDeriv_mul p ((hΓ_comp α μ ν).fun_mul (ht_d q μ)) (hV_d ν),
          partialDeriv_mul p (hΓ_comp α μ ν) (ht_d q μ),
          partialDeriv_comp_emb p (hΓ_d α μ ν) hemb_d]
      simp_rw [tangent]
      ring
    simp_rw [hpd_inner, Finset.sum_add_distrib]
    have hsecond :
        ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.tangent p ρ y *
            (partialDeriv q (fun z => V z σ) y +
              ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
                ls.ambient.christoffel σ μ ν (ls.emb y) * ls.tangent q μ y * V y ν) =
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.tangent p ρ y *
            partialDeriv q (fun z => V z σ) y) +
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.ambient.christoffel σ μ ν (ls.emb y) *
            ls.tangent p ρ y * ls.tangent q μ y * V y ν) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) rfl ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hsecond]
    abel
  rw [hexpand k l, hexpand l k]
  have hcomm_V : partialDeriv k (partialDeriv l (fun z => V z α)) y =
      partialDeriv l (partialDeriv k (fun z => V z α)) y :=
    partialDeriv_comm k l ls.isOpen_sliceDomain hy (hV α)
  have hcomm_e : ∀ μ : Fin (m + 1),
      partialDeriv k (ls.tangent l μ) y = partialDeriv l (ls.tangent k μ) y :=
    fun μ => partialDeriv_comm k l ls.isOpen_sliceDomain hy (hemb μ)
  have hcancel_e :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv k (ls.tangent l μ) y * V y ν =
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv l (ls.tangent k μ) y * V y ν :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hcomm_e μ]
  rw [hcomm_V, hcancel_e]
  -- Now only the derivative-of-Γ and quadratic-Γ terms survive
  have hderiv1 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        (∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
          ls.tangent k ρ y) * ls.tangent l μ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv ρ (ls.ambient.christoffel α σ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_lhs =>
      arg 2; ext σ; arg 2; ext ν; rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hderiv2 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        (∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
          ls.tangent l ρ y) * ls.tangent k μ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv σ (ls.ambient.christoffel α ρ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_lhs =>
      arg 2; ext ρ; arg 2; ext ν; rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => by ring
  have hquad1 :
      ∑ ρ : Fin (m + 1), ∑ lam : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y) *
          ls.tangent k ρ y * ls.tangent l σ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_rhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    trans (∑ ρ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ lam : Fin (m + 1),
      ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y) *
        ls.tangent k ρ y * ls.tangent l σ y * V y ν)
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ σ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
        ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y) *
          ls.tangent k ρ y * ls.tangent l σ y * V y ν)
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by ring
  have hquad2 :
      ∑ σ : Fin (m + 1), ∑ lam : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y) *
          ls.tangent l σ y * ls.tangent k ρ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_rhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    trans (∑ σ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ lam : Fin (m + 1),
      ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y) *
        ls.tangent l σ y * ls.tangent k ρ y * V y ν)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ ρ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
        ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y) *
          ls.tangent l σ y * ls.tangent k ρ y * V y ν)
      · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun lam _ => by ring
  have hriem :
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemann α ν ρ σ (ls.emb y) * V y ν * ls.tangent k ρ y * ls.tangent l σ y =
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv ρ (ls.ambient.christoffel α σ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) -
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv σ (ls.ambient.christoffel α ρ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) +
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) -
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) := by
    unfold MetricField.riemann
    simp_rw [sub_mul, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [hriem, ← hderiv1, ← hderiv2, ← hquad1, ← hquad2]
  ring

/-- Expansion of `D_k (D_l e_j) - D_l (D_k e_j)` in the adapted frame `{e_q, n}`:
`(D_k (D_l e_j) - D_l (D_k e_j))^α =
  ∑ q, (\hat{R}^q_{jkl} + s (K^q_l K_{jk} - K^q_k K_{jl})) e_q^α
  + s (\hat{\nabla}_l K_{jk} - \hat{\nabla}_k K_{jl}) n^α`. -/
theorem ambientCovDerivAlong_tangent_comm_frame {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 3) (hn : ls.IsSmoothNormal 2)
    (j k l : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) l β z) k α y -
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) k β z) l α y =
    (∑ q : Fin m,
      (ls.inducedMetric.riemann q j k l y +
        s * (ls.extCurvMixed q l y * ls.extCurv j k y -
             ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y) +
    s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
         ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
      ls.normal (ls.emb y) α := by
  have hg1 : ls.ambient.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hemb2 : ls.IsSmoothEmb 2 := hemb.of_le (by norm_num)
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  have hn1 : ls.IsSmoothNormal 1 := hn.of_le (by norm_num)
  have hh2 : ls.inducedMetric.IsSmooth 2 := ls.inducedMetric_isSmooth hg (by
    have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
    exact h21 ▸ hemb)
  have hΓh_d : ∀ p a b, DifferentiableAt ℝ (ls.inducedMetric.christoffel p a b) y :=
    fun p a b => ls.inducedMetric.differentiableAt_christoffel hy hh2 p a b
  have ht_d : ∀ p β, DifferentiableAt ℝ (ls.tangent p β) y :=
    fun p β => ls.differentiableAt_tangent hy (by norm_num) hemb p β
  have hK_d : ∀ a b, DifferentiableAt ℝ (ls.extCurv a b) y :=
    fun a b => ls.differentiableAt_extCurv hy hg hemb2 hn a b
  have hn_comp : ∀ β, DifferentiableAt ℝ (fun z => ls.normal (ls.emb z) β) y :=
    fun β => (ls.differentiableAt_normal hy le_rfl hn1 β).comp y
      (ls.differentiableAt_emb hy le_rfl hemb1)
  have hstep : ∀ p q : Fin m,
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) q β z) p α y =
        (∑ r : Fin m,
          (partialDeriv p (ls.inducedMetric.christoffel r q j) y +
            (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
              ls.inducedMetric.christoffel t q j y) -
            s * ls.extCurv q j y * ls.extCurvMixed r p y) * ls.tangent r α y) -
        s * (partialDeriv p (ls.extCurv q j) y +
          ∑ t : Fin m, ls.inducedMetric.christoffel t q j y * ls.extCurv p t y) *
          ls.normal (ls.emb y) α := by
    intro p q
    rw [ambientCovDerivAlong]
    rw [partialDeriv_congr_on p ls.isOpen_sliceDomain hy
        (fun z hz => ls.gauss_formula hz hg1 hemb2 hn1 q j α)]
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ t : Fin m,
        ls.inducedMetric.christoffel t q j z * ls.tangent t α z) y :=
      DifferentiableAt.fun_sum fun t _ => (hΓh_d t q j).fun_mul (ht_d t α)
    have hnorm_d : DifferentiableAt ℝ (fun z => s * ls.extCurv q j z * ls.normal (ls.emb z) α) y :=
      ((differentiableAt_const s).fun_mul (hK_d q j)).fun_mul (hn_comp α)
    rw [partialDeriv_sub p hsum_d hnorm_d,
        partialDeriv_sum Finset.univ p fun t _ => (hΓh_d t q j).fun_mul (ht_d t α),
        partialDeriv_mul p ((differentiableAt_const s).fun_mul (hK_d q j)) (hn_comp α),
        partialDeriv_const_mul p s (hK_d q j)]
    have hpd_tan : ∀ t : Fin m,
        partialDeriv p (fun z => ls.inducedMetric.christoffel t q j z * ls.tangent t α z) y =
          partialDeriv p (ls.inducedMetric.christoffel t q j) y * ls.tangent t α y +
            ls.inducedMetric.christoffel t q j y * partialDeriv p (ls.tangent t α) y :=
      fun t => partialDeriv_mul p (hΓh_d t q j) (ht_d t α)
    simp_rw [hpd_tan, Finset.sum_add_distrib]
    have hconn :
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y *
            ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) q ν y =
        (∑ t : Fin m, ls.inducedMetric.christoffel t q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.tangent t ν y)) -
        s * ls.extCurv q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.normal (ls.emb y) ν) := by
      have hsub : ∀ ν : Fin (m + 1),
          ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) q ν y =
          (∑ t : Fin m, ls.inducedMetric.christoffel t q j y * ls.tangent t ν y) -
            s * ls.extCurv q j y * ls.normal (ls.emb y) ν :=
        fun ν => ls.gauss_formula hy hg1 hemb2 hn1 q j ν
      simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        trans (∑ μ : Fin (m + 1), ∑ t : Fin m, ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y *
            (ls.inducedMetric.christoffel t q j y * ls.tangent t ν y))
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hconn]
    -- Combine `∂_p e_t^α + Γ^α_{μν} e_p^μ e_t^ν = (D_p e_t)^α` and apply Gauss formula
    have hcomb_tan :
        (∑ t : Fin m, ls.inducedMetric.christoffel t q j y * partialDeriv p (ls.tangent t α) y) +
        (∑ t : Fin m, ls.inducedMetric.christoffel t q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.tangent t ν y)) =
        (∑ r : Fin m,
          (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
            ls.inducedMetric.christoffel t q j y) * ls.tangent r α y) -
        s * (∑ t : Fin m, ls.inducedMetric.christoffel t q j y * ls.extCurv p t y) *
          ls.normal (ls.emb y) α := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ t : Fin m,
          ls.inducedMetric.christoffel t q j y * partialDeriv p (ls.tangent t α) y +
          ls.inducedMetric.christoffel t q j y *
            (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
              ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.tangent t ν y) =
          (∑ r : Fin m, ls.inducedMetric.christoffel r p t y *
            ls.inducedMetric.christoffel t q j y * ls.tangent r α y) -
          s * (ls.inducedMetric.christoffel t q j y * ls.extCurv p t y) *
            ls.normal (ls.emb y) α := by
        intro t
        have hg_pt := ls.gauss_formula hy hg1 hemb2 hn1 p t α
        unfold ambientCovDerivAlong at hg_pt
        rw [← mul_add, hg_pt, mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
      · rw [Finset.mul_sum, Finset.sum_mul]
    -- Combine `∂_p (n^α ∘ emb) + Γ^α_{μν} e_p^μ n^ν = (D_p (n ∘ emb))^α` and apply Weingarten formula
    have hcomb_norm :
        s * ls.extCurv q j y * partialDeriv p (fun z => ls.normal (ls.emb z) α) y +
        s * ls.extCurv q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.normal (ls.emb y) ν) =
        ∑ r : Fin m, s * ls.extCurv q j y * ls.extCurvMixed r p y * ls.tangent r α y := by
      have hw := ls.weingarten_formula hy hg1 hemb2 hn1 p α
      rw [← ls.ambientCovDerivAlong_normal hy hemb1 hn1 p α] at hw
      unfold ambientCovDerivAlong at hw
      rw [← mul_add, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hrhs_split :
        ∑ r : Fin m,
          (partialDeriv p (ls.inducedMetric.christoffel r q j) y +
            (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
              ls.inducedMetric.christoffel t q j y) -
            s * ls.extCurv q j y * ls.extCurvMixed r p y) * ls.tangent r α y =
        (∑ r : Fin m, partialDeriv p (ls.inducedMetric.christoffel r q j) y * ls.tangent r α y) +
        (∑ r : Fin m, (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
          ls.inducedMetric.christoffel t q j y) * ls.tangent r α y) -
        (∑ r : Fin m, s * ls.extCurv q j y * ls.extCurvMixed r p y * ls.tangent r α y) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrhs_split, ← hcomb_norm]
    linarith [hcomb_tan]
  rw [hstep k l, hstep l k]
  have htan_eq :
      (∑ r : Fin m,
        (partialDeriv k (ls.inducedMetric.christoffel r l j) y +
          (∑ t : Fin m, ls.inducedMetric.christoffel r k t y *
            ls.inducedMetric.christoffel t l j y) -
          s * ls.extCurv l j y * ls.extCurvMixed r k y) * ls.tangent r α y) -
      (∑ r : Fin m,
        (partialDeriv l (ls.inducedMetric.christoffel r k j) y +
          (∑ t : Fin m, ls.inducedMetric.christoffel r l t y *
            ls.inducedMetric.christoffel t k j y) -
          s * ls.extCurv k j y * ls.extCurvMixed r l y) * ls.tangent r α y) =
      ∑ q : Fin m,
        (ls.inducedMetric.riemann q j k l y +
          s * (ls.extCurvMixed q l y * ls.extCurv j k y -
               ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold MetricField.riemann
    rw [ls.extCurv_symm hy hg1 hemb2 hn1 l j, ls.extCurv_symm hy hg1 hemb2 hn1 k j]
    ring
  have hnorm_eq :
      -(s * (partialDeriv k (ls.extCurv l j) y +
        ∑ t : Fin m, ls.inducedMetric.christoffel t l j y * ls.extCurv k t y) *
        ls.normal (ls.emb y) α) +
      s * (partialDeriv l (ls.extCurv k j) y +
        ∑ t : Fin m, ls.inducedMetric.christoffel t k j y * ls.extCurv l t y) *
        ls.normal (ls.emb y) α =
      s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
           ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
        ls.normal (ls.emb y) α := by
    unfold MetricField.covDerivTensor02
    have hpd1 : partialDeriv k (ls.extCurv l j) y = partialDeriv k (fun z => ls.extCurv j l z) y :=
      partialDeriv_congr_on k ls.isOpen_sliceDomain hy
        (fun z hz => ls.extCurv_symm hz hg1 hemb2 hn1 l j)
    have hpd2 : partialDeriv l (ls.extCurv k j) y = partialDeriv l (fun z => ls.extCurv j k z) y :=
      partialDeriv_congr_on l ls.isOpen_sliceDomain hy
        (fun z hz => ls.extCurv_symm hz hg1 hemb2 hn1 k j)
    have hs1 : ∑ t : Fin m, ls.inducedMetric.christoffel t l j y * ls.extCurv k t y =
        ∑ t : Fin m, ls.inducedMetric.christoffel t l j y * ls.extCurv t k y :=
      Finset.sum_congr rfl fun t _ => by rw [ls.extCurv_symm hy hg1 hemb2 hn1 k t]
    have hs2 : ∑ t : Fin m, ls.inducedMetric.christoffel t k j y * ls.extCurv l t y =
        ∑ t : Fin m, ls.inducedMetric.christoffel t k j y * ls.extCurv t l y :=
      Finset.sum_congr rfl fun t _ => by rw [ls.extCurv_symm hy hg1 hemb2 hn1 l t]
    have hcancel :
        ∑ t : Fin m, ls.inducedMetric.christoffel t l k y * ls.extCurv j t y =
        ∑ t : Fin m, ls.inducedMetric.christoffel t k l y * ls.extCurv j t y :=
      Finset.sum_congr rfl fun t _ => by rw [ls.inducedMetric.christoffel_symm hy t l k]
    rw [hpd1, hpd2, hs1, hs2, hcancel]
    ring
  linarith [htan_eq, hnorm_eq]

/-- Helper: contracting `h_{iq} K^q_p` recovers `K_{ip}`. -/
theorem sum_h_mul_extCurvMixed {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain) (i p : Fin m) :
    ∑ q : Fin m, ls.inducedMetric.val y i q * ls.extCurvMixed q p y = ls.extCurv i p y := by
  unfold extCurvMixed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ l : Fin m, ∑ q : Fin m,
        ls.inducedMetric.val y i q * (ls.inducedMetric.inv y q l * ls.extCurv l p y)
      = ∑ l : Fin m,
          (∑ q : Fin m, ls.inducedMetric.val y i q * ls.inducedMetric.inv y q l) *
            ls.extCurv l p y := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ l : Fin m, (if i = l then (1 : ℝ) else 0) * ls.extCurv l p y := by
        refine Finset.sum_congr rfl fun l _ => by rw [ls.inducedMetric.sum_mul_inv hy i l]
    _ = ls.extCurv i p y := by simp

/-- **General Gauss equation** (arbitrary hypersurface, no Gaussian normal coordinates):
`∑ μ ν ρ σ, R_{μνρσ} e_i^μ e_j^ν e_k^ρ e_l^σ = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`. -/
theorem gauss_equation {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 3) (hn : ls.IsSmoothNormal 2)
    (i j k l : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y =
      ls.inducedMetric.riemannLower i j k l y +
        s * (ls.extCurv i l y * ls.extCurv j k y -
             ls.extCurv i k y * ls.extCurv j l y) := by
  have hemb2 : ls.IsSmoothEmb 2 := hemb.of_le (by norm_num)
  have htan2 : ∀ α, ContDiffOn ℝ 2 (ls.tangent j α) ls.sliceDomain :=
    fun α => ls.contDiffOn_tangent (k := 2) (by
      have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
      exact h21 ▸ hemb) j α
  -- Express LHS as `∑ μ α, g_{μα} e_i^μ (D_k (D_l e_j) - D_l (D_k e_j))^α`
  have hlhs :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y =
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
          (ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) l β z) k α y -
           ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) k β z) l α y) := by
    simp_rw [ls.ambientCovDerivAlong_comm hy hg hemb2 htan2 k l]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold MetricField.riemannLower
    conv_lhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    conv_rhs =>
      arg 2; ext α; rw [Finset.mul_sum]
      arg 2; ext ν; rw [Finset.mul_sum]
      arg 2; ext ρ; rw [Finset.mul_sum]
    trans (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ σ : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
        ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    · trans (∑ ν : Fin (m + 1), ∑ α : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
          ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y)
      · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hlhs]
  simp_rw [ls.ambientCovDerivAlong_tangent_comm_frame hy hg hemb hn j k l]
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Normal part vanishes by `normal_orth`
  have hnorm_zero :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
          (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
                ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
            ls.normal (ls.emb y) α) = 0 := by
    have hfac :
        ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
          ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
            (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
                  ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
              ls.normal (ls.emb y) α) =
        (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
              ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y)) *
          (∑ α : Fin (m + 1), ∑ μ : Fin (m + 1),
            ls.ambient.val (ls.emb y) α μ * ls.normal (ls.emb y) α * ls.tangent i μ y) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [ls.ambient.symm_apply (ls.emb_maps hy) μ α]
      ring
    rw [hfac, ls.normal_orth_tangent hy i, mul_zero]
  rw [hnorm_zero, add_zero]
  -- Tangential part contracts `g_{μα} e_i^μ e_q^α = h_{iq}`
  have htan :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
          (∑ q : Fin m,
            (ls.inducedMetric.riemann q j k l y +
              s * (ls.extCurvMixed q l y * ls.extCurv j k y -
                   ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y) =
      ∑ q : Fin m,
        ls.inducedMetric.val y i q *
          (ls.inducedMetric.riemann q j k l y +
            s * (ls.extCurvMixed q l y * ls.extCurv j k y -
                 ls.extCurvMixed q k y * ls.extCurv j l y)) := by
    simp_rw [Finset.mul_sum]
    trans (∑ μ : Fin (m + 1), ∑ q : Fin m, ∑ α : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
        ((ls.inducedMetric.riemann q j k l y +
          s * (ls.extCurvMixed q l y * ls.extCurv j k y -
               ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      change _ = (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y * ls.tangent q α y) * _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
  rw [htan]
  unfold MetricField.riemannLower
  have hsplit : ∀ q : Fin m,
      ls.inducedMetric.val y i q *
        (ls.inducedMetric.riemann q j k l y +
          s * (ls.extCurvMixed q l y * ls.extCurv j k y -
               ls.extCurvMixed q k y * ls.extCurv j l y)) =
      ls.inducedMetric.val y i q * ls.inducedMetric.riemann q j k l y +
        s * ((ls.inducedMetric.val y i q * ls.extCurvMixed q l y) * ls.extCurv j k y -
             (ls.inducedMetric.val y i q * ls.extCurvMixed q k y) * ls.extCurv j l y) :=
    fun q => by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ls.sum_h_mul_extCurvMixed hy i l, ls.sum_h_mul_extCurvMixed hy i k]

/-- **General Codazzi equation** (arbitrary hypersurface, no Gaussian normal coordinates):
`∑ μ ν ρ σ, R_{μνρσ} n^μ e_i^ν e_j^ρ e_k^σ = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`. -/
theorem codazzi_equation {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 3) (hn : ls.IsSmoothNormal 2)
    (i j k : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y =
      ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
        ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y := by
  have hemb2 : ls.IsSmoothEmb 2 := hemb.of_le (by norm_num)
  have htan2 : ∀ α, ContDiffOn ℝ 2 (ls.tangent i α) ls.sliceDomain :=
    fun α => ls.contDiffOn_tangent (k := 2) (by
      have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
      exact h21 ▸ hemb) i α
  -- Express LHS as `∑ μ α, g_{μα} n^μ (D_j (D_k e_i) - D_k (D_j e_i))^α`
  have hlhs :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y =
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
          (ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent i γ w) k β z) j α y -
           ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent i γ w) j β z) k α y) := by
    simp_rw [ls.ambientCovDerivAlong_comm hy hg hemb2 htan2 j k]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold MetricField.riemannLower
    conv_lhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    conv_rhs =>
      arg 2; ext α; rw [Finset.mul_sum]
      arg 2; ext ν; rw [Finset.mul_sum]
      arg 2; ext ρ; rw [Finset.mul_sum]
    trans (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ σ : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
        ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    · trans (∑ ν : Fin (m + 1), ∑ α : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
          ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y)
      · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hlhs]
  simp_rw [ls.ambientCovDerivAlong_tangent_comm_frame hy hg hemb hn i j k]
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Tangential part vanishes by `normal_orth`
  have htan_zero :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
          (∑ q : Fin m,
            (ls.inducedMetric.riemann q i j k y +
              s * (ls.extCurvMixed q k y * ls.extCurv i j y -
                   ls.extCurvMixed q j y * ls.extCurv i k y)) * ls.tangent q α y) = 0 := by
    simp_rw [Finset.mul_sum]
    trans (∑ μ : Fin (m + 1), ∑ q : Fin m, ∑ α : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
        ((ls.inducedMetric.riemann q i j k y +
          s * (ls.extCurvMixed q k y * ls.extCurv i j y -
               ls.extCurvMixed q j y * ls.extCurv i k y)) * ls.tangent q α y))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hfac :
          ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
            ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
              ((ls.inducedMetric.riemann q i j k y +
                s * (ls.extCurvMixed q k y * ls.extCurv i j y -
                     ls.extCurvMixed q j y * ls.extCurv i k y)) * ls.tangent q α y) =
          (ls.inducedMetric.riemann q i j k y +
            s * (ls.extCurvMixed q k y * ls.extCurv i j y -
                 ls.extCurvMixed q j y * ls.extCurv i k y)) *
            (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
              ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ * ls.tangent q α y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hfac, ls.normal_orth_tangent hy q, mul_zero]
  rw [htan_zero, zero_add]
  -- Normal part contracts `g_{μα} n^μ n^α = s`, and `s * s = 1`
  have hnorm :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
          (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
                ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y) *
            ls.normal (ls.emb y) α) =
      (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
            ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y)) *
        (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
          ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ * ls.normal (ls.emb y) α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hnorm, ls.normal_unit y hy]
  have hss := ls.s_mul_s
  linear_combination
    (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
     ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y) * hss

end GaussCodazzi

end LevelSetHypersurface

end PseudoRiemannian
