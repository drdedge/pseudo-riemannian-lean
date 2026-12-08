import PseudoRiemannian.Hypersurface.LevelSet.Basic

/-!
# Gauss and Weingarten formulas for general level-set hypersurfaces

This file proves metric compatibility of `ambientCovDerivAlong`, symmetry of the extrinsic curvature
(`extCurv_symm`), the Gauss formula (`gauss_formula`), and the Weingarten formula
(`weingarten_formula`) for an arbitrary `LevelSetHypersurface m s`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace LevelSetHypersurface

variable {m : ℕ} {s : ℝ} (ls : LevelSetHypersurface m s)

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

end LevelSetHypersurface

end PseudoRiemannian
