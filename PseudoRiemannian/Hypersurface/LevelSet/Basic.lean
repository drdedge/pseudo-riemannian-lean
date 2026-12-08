import PseudoRiemannian.Basic.Riemann
import PseudoRiemannian.Matter.StressEnergy

/-!
# General level-set hypersurfaces: definitions, regularity, and frame decomposition

This file defines `LevelSetHypersurface m s`, constructs it from a level-set function via
`LevelSetHypersurface.ofLevelSet`, establishes regularity lemmas for the embedding, induced metric,
and extrinsic curvature, and proves completeness of the adapted frame `{n, e_0, …, e_{m-1}}`
(`frame_decompose`).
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

end LevelSetHypersurface

end PseudoRiemannian
